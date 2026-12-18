#requires -Version 5.1
<#
.SYNOPSIS
Checks prerequisites, installs the pinned Windows MSVC toolchain, and builds Yuz.
.DESCRIPTION
Windows x64 only. Builds trusted source from FallingSkyQwQ/yuz, not crates.io.
May install Git and VS 2022 C++ Build Tools through winget (UAC may be required).
Rustup's default toolchain is not changed. Only the user's Path is persisted.
.EXAMPLE
.\install.ps1 -CheckOnly
.EXAMPLE
.\install.ps1 -SkipToolchainInstall -NoPathUpdate -Ref main
.PARAMETER CheckOnly
Read-only local prerequisite report. No downloads, installs, directories or Path changes.
.PARAMETER SkipToolchainInstall
Fail if Git, native build tools, rustup, cargo or the pinned MSVC toolchain are missing.
.PARAMETER NoPathUpdate
Do not persist Path changes. The current process may still use discovered tool directories.
.PARAMETER Prefix
Cargo installation root. Defaults to USERPROFILE\.yuz; executable goes in bin\yuz.exe.
.PARAMETER Ref
Branch, tag or full 40-character commit from the fixed public GitHub repository.
#>
[CmdletBinding()]
param(
    [switch] $CheckOnly,
    [switch] $SkipToolchainInstall,
    [switch] $NoPathUpdate,
    [string] $Prefix = (Join-Path $env:USERPROFILE '.yuz'),
    [ValidateScript({
        if ([string]::IsNullOrWhiteSpace($_) -or $_.Length -gt 240 -or
            $_ -notmatch '^[A-Za-z0-9_][A-Za-z0-9._/-]*$' -or
            $_ -match '\.\.|//|(^|/)\.|\.lock($|/)|[./]$') {
            throw 'Ref must be a safe Git branch, tag or full 40-character commit (no options or revision expressions).'
        }
        $true
    })]
    [string] $Ref = 'main'
)

Set-StrictMode -Version 2.0
$ErrorActionPreference = 'Stop'
$script:Repository = 'https://github.com/FallingSkyQwQ/yuz.git'
$script:Version = '1.99.1'
# A full selector avoids silently using an existing GNU default host.
$script:Target = 'x86_64-pc-windows-msvc'
$script:Toolchain = "$($script:Version)-$($script:Target)"
$script:CachePath = $null
$script:CacheName = $null
$script:TempRoot = $null
$script:WorkspaceRoot = [IO.Path]::GetFullPath((Get-Location).ProviderPath).TrimEnd('\')

function Test-Within([string] $Path, [string] $Root) {
    $rootPath = $Root.TrimEnd('\')
    return $Path.Equals($rootPath, [StringComparison]::OrdinalIgnoreCase) -or
        $Path.StartsWith($rootPath + '\', [StringComparison]::OrdinalIgnoreCase)
}

function Assert-NoReparseAncestors([string] $Path) {
    $cursor = $Path
    while ($cursor) {
        if (Test-Path -LiteralPath $cursor) {
            $item = Get-Item -LiteralPath $cursor -Force
            if (($item.Attributes -band [IO.FileAttributes]::ReparsePoint) -ne 0) {
                throw "Refusing a path through a junction or symbolic link: $cursor"
            }
        }
        $parent = [IO.Directory]::GetParent($cursor)
        if ($null -eq $parent) { break }
        $cursor = $parent.FullName
    }
}

function Get-SafePrefix([string] $Path) {
    if ([string]::IsNullOrWhiteSpace($Path) -or $Path -notmatch '^[A-Za-z]:[\\/]') {
        throw 'Prefix must be an absolute local drive path, not a UNC path or drive root.'
    }
    if ($Path -match '[<>"|?*\x00-\x1f]' -or $Path.Substring(2).Contains(':')) {
        throw 'Prefix contains invalid Windows path characters or an alternate data stream.'
    }
    $full = [IO.Path]::GetFullPath($Path).TrimEnd('\')
    if (@($full -split '\\' | Select-Object -Skip 1 | Where-Object { $_ -match '[.\s]$' }).Count) {
        throw 'Prefix components cannot end in a dot or whitespace.'
    }
    if ($full -match '^[A-Za-z]:$') { throw 'Prefix cannot be a drive root.' }
    if ((Test-Path -LiteralPath $full) -and -not (Test-Path -LiteralPath $full -PathType Container)) {
        throw "Prefix is not a directory: $full"
    }
    foreach ($protected in @($env:USERPROFILE, $script:WorkspaceRoot, [IO.Path]::GetTempPath())) {
        if ($protected -and (Test-Within ([IO.Path]::GetFullPath($protected)) $full)) {
            throw "Prefix cannot equal or contain the profile, workspace or temporary root: $full"
        }
    }
    foreach ($system in @($env:SystemRoot, $env:ProgramFiles, ${env:ProgramFiles(x86)}, $env:ProgramData)) {
        if ($system) {
            $systemPath = [IO.Path]::GetFullPath($system).TrimEnd('\')
            if ((Test-Within $full $systemPath) -or (Test-Within $systemPath $full)) {
                throw "Use a non-system installation prefix: $full"
            }
        }
    }
    Assert-NoReparseAncestors (Join-Path $full 'bin\yuz.exe')
    foreach ($metadata in @('.crates.toml', '.crates2.json')) {
        Assert-NoReparseAncestors (Join-Path $full $metadata)
    }
    return $full
}

# All external processes go through this checked boundary (including read-only probes).
function Invoke-Native {
    param([string] $Exe, [string[]] $Arguments, [switch] $Capture,
        [int[]] $AllowedExitCodes = @(0))
    $previous = $ErrorActionPreference
    try {
        $ErrorActionPreference = 'Continue'
        $PSNativeCommandUseErrorActionPreference = $false
        $global:LASTEXITCODE = $null
        $output = @(& $Exe @Arguments 2>&1)
        $code = $global:LASTEXITCODE
    } finally { $ErrorActionPreference = $previous }
    if ($null -eq $code) { throw "Could not start native executable: $Exe" }
    $lines = @($output | ForEach-Object { $_.ToString() })
    if ($AllowedExitCodes -notcontains $code) {
        if ($lines.Count) { Write-Host ($lines -join [Environment]::NewLine) }
        throw "$([IO.Path]::GetFileName($Exe)) failed (exit $code)."
    }
    if ($Capture) { return $lines }
    if ($lines.Count) { Write-Host ($lines -join [Environment]::NewLine) }
    return $code
}

function Find-Executable([string] $Name, [string[]] $Candidates) {
    foreach ($candidate in $Candidates) {
        if ($candidate -and (Test-Path -LiteralPath $candidate -PathType Leaf)) {
            return [IO.Path]::GetFullPath($candidate)
        }
    }
    $command = Get-Command -Name $Name -CommandType Application -ErrorAction SilentlyContinue |
        Select-Object -First 1
    if ($command) { return $command.Source }
    return $null
}

function Get-Tools {
    $homes = @()
    if ($env:CARGO_HOME) { $homes += [IO.Path]::GetFullPath($env:CARGO_HOME) }
    $homes += (Join-Path $env:USERPROFILE '.cargo')
    $rustupPaths = @($homes | ForEach-Object { Join-Path $_ 'bin\rustup.exe' })
    $cargoPaths = @($homes | ForEach-Object { Join-Path $_ 'bin\cargo.exe' })
    $gitPaths = @()
    foreach ($base in @($env:ProgramFiles, ${env:ProgramFiles(x86)}, $env:LOCALAPPDATA)) {
        if ($base) {
            $gitPaths += (Join-Path $base 'Git\cmd\git.exe')
            $gitPaths += (Join-Path $base 'Programs\Git\cmd\git.exe')
        }
    }
    $rustup = Find-Executable 'rustup.exe' $rustupPaths
    $cargo = Find-Executable 'cargo.exe' $cargoPaths
    $git = Find-Executable 'git.exe' $gitPaths
    $pinned = $false
    $targetInstalled = $false
    if ($git) {
        try { $null = Invoke-Native $git @('--version') -Capture }
        catch { Write-Warning "Git probe failed: $($_.Exception.Message)"; $git = $null }
    }
    if ($rustup) {
        try {
            $list = @(Invoke-Native $rustup @('toolchain', 'list') -Capture)
            $pinned = @($list | Where-Object { ($_ -split '\s+')[0] -eq $script:Toolchain }).Count -gt 0
            if ($pinned) {
                $targets = @(Invoke-Native $rustup @('target', 'list', '--installed', '--toolchain', $script:Toolchain) -Capture)
                $targetInstalled = $targets -contains $script:Target
                $null = Invoke-Native $rustup @('run', $script:Toolchain, 'cargo', '--version') -Capture
                if ($cargo) {
                    try { $null = Invoke-Native $cargo @("+$($script:Toolchain)", '--version') -Capture }
                    catch { Write-Warning "Cargo proxy probe failed: $($_.Exception.Message)"; $cargo = $null }
                }
            }
        } catch {
            Write-Warning "Rustup/toolchain probe failed: $($_.Exception.Message)"
            $pinned = $false
        }
    }
    return [pscustomobject]@{ Git = $git; Rustup = $rustup; Cargo = $cargo;
        Pinned = $pinned; TargetInstalled = $targetInstalled }
}

function Get-NativeTools {
    $vswhere = $null
    if (${env:ProgramFiles(x86)}) {
        $vswhere = Join-Path ${env:ProgramFiles(x86)} 'Microsoft Visual Studio\Installer\vswhere.exe'
    }
    if (-not $vswhere -or -not (Test-Path -LiteralPath $vswhere -PathType Leaf)) { return $null }
    try {
        $common = @('-products', '*', '-nologo', '-utf8')
        $vc = @(Invoke-Native $vswhere ($common + @('-requires',
            'Microsoft.VisualStudio.Component.VC.Tools.x86.x64', '-property', 'installationPath')) -Capture)
        $sdkInstances = @(Invoke-Native $vswhere ($common + @('-requiresAny', '-requires',
            'Microsoft.VisualStudio.Component.Windows10SDK.*', 'Microsoft.VisualStudio.Component.Windows11SDK.*',
            '-property', 'installationPath')) -Capture)
        $installation = $null
        foreach ($path in $vc) {
            if ($sdkInstances -notcontains $path) { continue }
            $msvc = Join-Path $path 'VC\Tools\MSVC'
            if (-not (Test-Path -LiteralPath $msvc -PathType Container)) { continue }
            foreach ($version in @(Get-ChildItem -LiteralPath $msvc -Directory | Sort-Object Name -Descending)) {
                $bin = Join-Path $version.FullName 'bin\Hostx64\x64'
                if ((Test-Path -LiteralPath (Join-Path $bin 'cl.exe') -PathType Leaf) -and
                    (Test-Path -LiteralPath (Join-Path $bin 'link.exe') -PathType Leaf)) {
                    $installation = $path; break
                }
            }
            if ($installation) { break }
        }
        if (-not $installation) { return $null }
        $roots = @()
        foreach ($key in @('HKLM:\SOFTWARE\Microsoft\Windows Kits\Installed Roots',
            'HKLM:\SOFTWARE\WOW6432Node\Microsoft\Windows Kits\Installed Roots')) {
            $properties = Get-ItemProperty -LiteralPath $key -Name KitsRoot10 -ErrorAction SilentlyContinue
            if ($properties) { $roots += $properties.KitsRoot10 }
        }
        if ($env:ProgramFiles) { $roots += (Join-Path $env:ProgramFiles 'Windows Kits\10') }
        if (${env:ProgramFiles(x86)}) { $roots += (Join-Path ${env:ProgramFiles(x86)} 'Windows Kits\10') }
        foreach ($root in @($roots | Select-Object -Unique)) {
            $include = Join-Path $root 'Include'
            if (-not (Test-Path -LiteralPath $include -PathType Container)) { continue }
            foreach ($version in @(Get-ChildItem -LiteralPath $include -Directory | Sort-Object Name -Descending)) {
                if ($version.Name -notmatch '^10\.0\.\d+\.\d+$') { continue }
                $required = @("Include\$($version.Name)\um\Windows.h",
                    "Include\$($version.Name)\shared\sdkddkver.h", "Include\$($version.Name)\ucrt\stdio.h",
                    "Lib\$($version.Name)\um\x64\kernel32.lib", "Lib\$($version.Name)\ucrt\x64\ucrt.lib",
                    "bin\$($version.Name)\x64\rc.exe")
                $missing = @($required | Where-Object { -not (Test-Path -LiteralPath (Join-Path $root $_) -PathType Leaf) })
                if (-not $missing.Count) {
                    return [pscustomobject]@{ VisualStudio = $installation; Sdk = "$root ($($version.Name))" }
                }
            }
        }
    } catch { Write-Warning "VS/SDK probe failed: $($_.Exception.Message)" }
    return $null
}

function Get-PathEntry([string] $Entry) {
    $expanded = [Environment]::ExpandEnvironmentVariables($Entry.Trim().Trim('"')).Replace('/', '\')
    try { if ([IO.Path]::IsPathRooted($expanded)) { $expanded = [IO.Path]::GetFullPath($expanded) } } catch { }
    return $expanded.TrimEnd('\')
}

function Add-ProcessPath([string] $Directory) {
    if (-not $Directory) { return }
    $known = @($env:Path -split ';' | ForEach-Object { Get-PathEntry $_ })
    if ($known -notcontains $Directory.TrimEnd('\')) { $env:Path = $Directory + ';' + $env:Path }
}

function Refresh-ToolPath($Tools) {
    foreach ($exe in @($Tools.Git, $Tools.Rustup, $Tools.Cargo)) {
        if ($exe) { Add-ProcessPath ([IO.Path]::GetDirectoryName($exe)) }
    }
}

function Find-Winget {
    $exe = Find-Executable 'winget.exe' @()
    if ($exe) {
        try { $null = Invoke-Native $exe @('--version') -Capture; return $exe }
        catch { Write-Warning "winget is not usable: $($_.Exception.Message)" }
    }
    return $null
}

function Install-WingetPackage([string] $Id, [string] $Override) {
    $winget = Find-Winget
    if (-not $winget) {
        throw 'winget is missing. Install/update Microsoft App Installer: https://apps.microsoft.com/detail/9nblggh4nns1 . See https://learn.microsoft.com/windows/package-manager/winget/ . Then rerun this script.'
    }
    $arguments = @('install', '--id', $Id, '--exact', '--source', 'winget',
        '--accept-package-agreements', '--accept-source-agreements', '--disable-interactivity')
    if ($Override) { $arguments += @('--override', $Override) } else { $arguments += '--silent' }
    Write-Host "Installing $Id via winget. Administrative approval may be required."
    # winget may translate MSI 3010 to its own signed HRESULT.
    $rebootCodes = @(3010, -1978334967, -1978334966, -1978334965)
    $code = Invoke-Native $winget $arguments -AllowedExitCodes (@(0) + $rebootCodes)
    if ($rebootCodes -contains $code) {
        throw 'Installer requires a Windows restart (3010/reboot status). Restart and rerun; Yuz has not been built.'
    }
}

function New-Cache {
    $script:TempRoot = [IO.Path]::GetFullPath([IO.Path]::GetTempPath()).TrimEnd('\')
    if ($script:TempRoot -notmatch '^[A-Za-z]:\\.+' -or
        -not (Test-Path -LiteralPath $script:TempRoot -PathType Container)) {
        throw 'TEMP must be an existing non-root local directory.'
    }
    Assert-NoReparseAncestors $script:TempRoot
    $script:CacheName = 'yuz-install-' + [Guid]::NewGuid().ToString('N')
    $candidate = [IO.Path]::GetFullPath((Join-Path $script:TempRoot $script:CacheName))
    if ((Test-Within $candidate $script:WorkspaceRoot) -or (Test-Within $candidate $Prefix) -or
        (Test-Within $Prefix $candidate) -or (Test-Path -LiteralPath $candidate)) {
        throw 'Refusing overlapping/existing temporary checkout; use a TEMP outside the workspace and Prefix.'
    }
    $null = New-Item -ItemType Directory -Path $candidate
    $script:CachePath = $candidate
}

function Remove-Cache {
    if (-not $script:CachePath) { return }
    try {
        $full = [IO.Path]::GetFullPath($script:CachePath).TrimEnd('\')
        if ($script:CacheName -notmatch '^yuz-install-[0-9a-f]{32}$' -or
            [IO.Path]::GetFileName($full) -cne $script:CacheName -or
            [IO.Directory]::GetParent($full).FullName -ine $script:TempRoot -or
            -not (Test-Within $full $script:TempRoot) -or
            (Test-Within $full $script:WorkspaceRoot) -or (Test-Within $full $Prefix) -or
            (Test-Within $Prefix $full)) { throw 'Temporary path guard failed.' }
        if (-not (Test-Path -LiteralPath $full)) { return }
        Assert-NoReparseAncestors $full
        $resolved = (Resolve-Path -LiteralPath $full).ProviderPath.TrimEnd('\')
        if ($resolved -ine $full) { throw 'Temporary path resolved elsewhere.' }
        # Never traverse or recursively delete a tree containing reparse points on PS 5.1.
        $pending = New-Object 'System.Collections.Generic.Stack[string]'
        $pending.Push($full)
        while ($pending.Count) {
            foreach ($item in @(Get-ChildItem -LiteralPath $pending.Pop() -Force)) {
                if (($item.Attributes -band [IO.FileAttributes]::ReparsePoint) -ne 0) {
                    throw "Reparse point in cache: $($item.FullName)"
                }
                if ($item.PSIsContainer) { $pending.Push($item.FullName) }
            }
        }
        Remove-Item -LiteralPath $full -Recurse -Force
    } catch { Write-Warning "Temporary files retained at $($script:CachePath): $($_.Exception.Message)" }
}

# Fixed official host, HTTPS-only redirects, bounded downloads, no shell evaluation.
function Receive-OfficialFile([string] $Uri, [string] $Destination, [long] $Limit, [switch] $AllowNotFound) {
    $url = [Uri] $Uri
    for ($redirect = 0; $redirect -lt 6; $redirect++) {
        if ($url.Scheme -cne 'https' -or $url.Host -ine 'static.rust-lang.org') {
            throw 'Rustup download must stay on HTTPS static.rust-lang.org.'
        }
        $request = [Net.HttpWebRequest]::Create($url)
        $request.AllowAutoRedirect = $false
        $request.Timeout = 30000
        $request.ReadWriteTimeout = 120000
        $response = $null
        try {
            try { $response = $request.GetResponse() }
            catch [Net.WebException] {
                if ($AllowNotFound -and $_.Exception.Response -and
                    [int]$_.Exception.Response.StatusCode -eq 404) {
                    $_.Exception.Response.Close(); return $false
                }
                if ($_.Exception.Response) { $_.Exception.Response.Close() }
                throw
            }
            $status = [int]$response.StatusCode
            if (@(301, 302, 303, 307, 308) -contains $status) {
                $url = [Uri]::new($url, $response.Headers['Location']); continue
            }
            if ($status -ne 200) { throw "Rustup endpoint returned HTTP $status." }
            if ($response.ContentLength -gt $Limit) { throw 'Rustup download exceeds size limit.' }
            $inputStream = $response.GetResponseStream()
            $outputStream = $null
            try {
                $outputStream = [IO.File]::Open($Destination, [IO.FileMode]::CreateNew, [IO.FileAccess]::Write)
                $buffer = New-Object byte[] 65536
                $total = 0L
                while (($count = $inputStream.Read($buffer, 0, $buffer.Length)) -gt 0) {
                    $total += $count
                    if ($total -gt $Limit) { throw 'Rustup download exceeds size limit.' }
                    $outputStream.Write($buffer, 0, $count)
                }
                if ($total -eq 0) { throw 'Rustup download was empty.' }
            } finally {
                if ($outputStream) { $outputStream.Dispose() }
                $inputStream.Dispose()
            }
            return $true
        } finally { if ($response) { $response.Close() } }
    }
    throw 'Too many Rustup HTTPS redirects.'
}

function Install-Rustup {
    $exe = Join-Path $script:CachePath 'rustup-init.exe'
    $sum = $exe + '.sha256'
    $base = "https://static.rust-lang.org/rustup/dist/$($script:Target)/rustup-init.exe"
    $previousTls = [Net.ServicePointManager]::SecurityProtocol
    try {
        [Net.ServicePointManager]::SecurityProtocol = $previousTls -bor [Net.SecurityProtocolType]::Tls12
        $provided = Receive-OfficialFile ($base + '.sha256') $sum 4096 -AllowNotFound
        $null = Receive-OfficialFile $base $exe (64MB)
    } finally { [Net.ServicePointManager]::SecurityProtocol = $previousTls }
    if ($provided) {
        $text = [IO.File]::ReadAllText($sum).Trim()
        if ($text -notmatch '^([0-9a-fA-F]{64})(?:[ \t]+[^\r\n]+)?$') { throw 'Invalid official rustup SHA256 file.' }
        $expected = $Matches[1]
        $actual = (Get-FileHash -LiteralPath $exe -Algorithm SHA256).Hash
        if ($actual -ine $expected) { throw 'Rustup SHA256 mismatch; installer was not executed.' }
        Write-Host 'Verified official rustup-init SHA256.'
    } else {
        Write-Warning 'Official .sha256 returned 404. Rustup uses HTTPS transport without a published checksum.'
    }
    $null = Invoke-Native $exe @('-y', '--profile', 'minimal', '--no-modify-path',
        '--default-toolchain', 'none')
}

function Update-UserPath([string] $Directory) {
    $key = [Microsoft.Win32.Registry]::CurrentUser.CreateSubKey('Environment')
    try {
        $raw = [string]$key.GetValue('Path', '', [Microsoft.Win32.RegistryValueOptions]::DoNotExpandEnvironmentNames)
        $entries = @($raw -split ';' | ForEach-Object { Get-PathEntry $_ })
        if ($entries -contains $Directory.TrimEnd('\')) { Write-Host 'User Path already contains Yuz bin.'; return }
        $kind = [Microsoft.Win32.RegistryValueKind]::ExpandString
        if ($key.GetValueNames() -contains 'Path') { $kind = $key.GetValueKind('Path') }
        if (@([Microsoft.Win32.RegistryValueKind]::String, [Microsoft.Win32.RegistryValueKind]::ExpandString) -notcontains $kind) {
            throw 'User Path registry value has an unsupported type; update it manually.'
        }
        $separator = ';'
        if (-not $raw -or $raw.EndsWith(';')) { $separator = '' }
        $key.SetValue('Path', $raw + $separator + $Directory, $kind)
    } finally { $key.Dispose() }
    try {
        if (-not ('YuzInstaller.PathNotification' -as [type])) {
            Add-Type -TypeDefinition @"
using System;
using System.Runtime.InteropServices;
namespace YuzInstaller {
    public static class PathNotification {
        [DllImport("user32.dll", CharSet = CharSet.Unicode, SetLastError = true)]
        public static extern IntPtr SendMessageTimeout(IntPtr hwnd, uint message, IntPtr wParam,
            string lParam, uint flags, uint timeout, out UIntPtr result);
    }
}
"@
        }
        $result = [UIntPtr]::Zero
        $sent = [YuzInstaller.PathNotification]::SendMessageTimeout([IntPtr]65535, 26,
            [IntPtr]::Zero, 'Environment', 2, 5000, [ref]$result)
        if ($sent -eq [IntPtr]::Zero) { Write-Warning 'Path saved; sign out/in if new terminals retain the old environment.' }
    } catch { Write-Warning 'Path saved; sign out/in if new terminals retain the old environment.' }
    Write-Host 'Updated user Path only. Restart the terminal to use yuz.'
}

function Invoke-YuzInstall {
    if ([Environment]::OSVersion.Platform -ne [PlatformID]::Win32NT) {
        throw 'This installer supports Windows x64 only, not ARM or Linux.'
    }
    # OSArchitecture remains correct under x64 emulation on ARM and without env vars.
    $runtimeInfo = 'System.Runtime.InteropServices.RuntimeInformation' -as [type]
    if ($runtimeInfo) {
        $architecture = $runtimeInfo::OSArchitecture.ToString()
    } else {
        $processors = @(Get-CimInstance -ClassName Win32_Processor -ErrorAction Stop)
        $architecture = 'Unsupported'
        if ($processors.Count -gt 0 -and @($processors | Where-Object { $_.Architecture -ne 9 }).Count -eq 0) {
            $architecture = 'X64'
        }
    }
    if ($architecture -ine 'X64') { throw 'This installer supports Windows x64 only, not ARM or Linux.' }
    if ([IntPtr]::Size -ne 8) { throw 'Run 64-bit PowerShell 5.1 or newer on Windows x64.' }
    $script:Prefix = Get-SafePrefix $Prefix
    $tools = Get-Tools
    $native = Get-NativeTools
    if ($tools.Git -and $Ref -notmatch '^[0-9a-fA-F]{40}$') {
        $null = Invoke-Native $tools.Git @('check-ref-format', '--branch', $Ref) -Capture
    }
    $missing = New-Object 'System.Collections.Generic.List[string]'
    if (-not $tools.Git) { $missing.Add('Git (winget: Git.Git)') }
    if (-not $native) { $missing.Add('VS C++ x64/x86 tools and Windows 10/11 SDK (winget: Microsoft.VisualStudio.2022.BuildTools)') }
    if (-not $tools.Rustup) { $missing.Add('rustup.exe (official Windows x64 rustup installer)') }
    if (-not $tools.Cargo) { $missing.Add('cargo.exe (rustup proxy in CARGO_HOME/bin or USERPROFILE/.cargo/bin)') }
    if (-not $tools.Pinned -or -not $tools.TargetInstalled) { $missing.Add("Rust $($script:Toolchain) with MSVC target") }
    Write-Host "Source: $($script:Repository) @ $Ref"
    Write-Host "Install root: $Prefix"
    Write-Host "Git: $($tools.Git)"
    Write-Host "Rustup: $($tools.Rustup); cargo: $($tools.Cargo)"
    if ($native) { Write-Host "VS: $($native.VisualStudio); SDK: $($native.Sdk)" }
    foreach ($requirement in $missing) { Write-Host "Missing: $requirement" }
    if ($CheckOnly) {
        if ($missing.Count -eq 0) { Write-Host 'All local prerequisites detected.' }
        $winget = Find-Winget
        if ($winget) { Write-Host "winget: $winget" }
        else { Write-Host 'winget not found (only needed to install missing Git or VS C++/SDK).';
            Write-Host 'Microsoft App Installer: https://apps.microsoft.com/detail/9nblggh4nns1' }
        Write-Host 'CheckOnly: no downloads, installs or Path changes. GitHub ref/network/build not tested.'
        return
    }
    if ($SkipToolchainInstall -and $missing.Count) {
        throw 'Missing prerequisites; -SkipToolchainInstall forbids installing them. Install the reported requirements first.'
    }
    Refresh-ToolPath $tools
    if (-not $tools.Git) {
        Install-WingetPackage 'Git.Git' ''
        $tools = Get-Tools
        if (-not $tools.Git) { throw 'Git installation finished, but git.exe was not found. Restart your terminal and rerun.' }
        Refresh-ToolPath $tools
    }
    if (-not $native) {
        Install-WingetPackage 'Microsoft.VisualStudio.2022.BuildTools' '--passive --wait --norestart --add Microsoft.VisualStudio.Workload.VCTools --includeRecommended'
        $native = Get-NativeTools
        if (-not $native) {
            throw 'C++/SDK still missing or VS setup pending a reboot. Restart; repair VS Build Tools with C++ and Windows 10/11 SDK, then rerun. https://visualstudio.microsoft.com/downloads/'
        }
    }
    New-Cache
    if (-not $tools.Rustup -or -not $tools.Cargo) {
        Install-Rustup
        $tools = Get-Tools
        if (-not $tools.Rustup -or -not $tools.Cargo) { throw 'rustup/cargo not found after installation; check CARGO_HOME and USERPROFILE/.cargo/bin.' }
        Refresh-ToolPath $tools
    }
    if (-not $tools.Pinned -or -not $tools.TargetInstalled) {
        Write-Host "Installing pinned Rust $($script:Toolchain); your default toolchain is unchanged."
        $null = Invoke-Native $tools.Rustup @('toolchain', 'install', $script:Toolchain, '--profile', 'minimal', '--target', $script:Target)
        $tools = Get-Tools
        if (-not $tools.Pinned -or -not $tools.TargetInstalled) { throw 'Pinned MSVC toolchain did not pass the local check.' }
    }
    $checkout = Join-Path $script:CachePath 'source'
    $null = Invoke-Native $tools.Git @('init', '--quiet', $checkout)
    $null = Invoke-Native $tools.Git @('-C', $checkout, 'remote', 'add', 'origin', $script:Repository)
    $remote = @(Invoke-Native $tools.Git @('-C', $checkout, 'remote', 'get-url', '--all', 'origin') -Capture)
    if ($remote.Count -ne 1 -or $remote[0] -cne $script:Repository) {
        throw 'Git remote was rewritten or is not exactly the authorized HTTPS repository; check Git insteadOf configuration.'
    }
    if ($Ref -notmatch '^[0-9a-fA-F]{40}$') {
        $null = Invoke-Native $tools.Git @('check-ref-format', '--branch', $Ref) -Capture
    }
    $null = Invoke-Native $tools.Git @('-C', $checkout, '-c', 'protocol.file.allow=never', '-c', 'protocol.ext.allow=never',
        'fetch', '--depth', '1', 'origin', $Ref)
    $null = Invoke-Native $tools.Git @('-C', $checkout, 'checkout', '--detach', 'FETCH_HEAD')
    $commit = @(Invoke-Native $tools.Git @('-C', $checkout, 'rev-parse', 'HEAD') -Capture)
    if ($commit.Count -ne 1 -or $commit[0] -notmatch '^[0-9a-fA-F]{40}$') { throw 'Invalid checkout commit.' }
    Write-Host "Building commit $($commit[0]) with Rust $($script:Version) (default features, no LLVM)."
    $null = Get-SafePrefix $Prefix
    Push-Location -LiteralPath $checkout
    try {
        $null = Invoke-Native $tools.Cargo @("+$($script:Toolchain)", 'install', '--path', $checkout,
            '--locked', '--force', '--root', $Prefix, '--target', $script:Target)
    } finally { Pop-Location }
    $bin = Join-Path $Prefix 'bin'
    $installed = Join-Path $bin 'yuz.exe'
    if (-not (Test-Path -LiteralPath $installed -PathType Leaf)) { throw "Cargo succeeded but executable is missing: $installed" }
    $null = Invoke-Native $installed @('--version')
    Add-ProcessPath $bin
    if (-not $NoPathUpdate) {
        try { Update-UserPath $bin }
        catch { Write-Warning "Yuz installed, but user Path was not updated: $($_.Exception.Message). Add $bin manually." }
    } else { Write-Host 'NoPathUpdate: user Path unchanged. Use the full executable path in future terminals.' }
    Write-Host "Installed and verified: $installed"
}

try { Invoke-YuzInstall }
catch { Write-Error -Message $_.Exception.Message -ErrorAction Continue; exit 1 }
finally { Remove-Cache }
