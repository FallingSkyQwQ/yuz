'use strict';

const vscode = require('vscode');
const cp = require('child_process');
const fs = require('fs');
const path = require('path');
const { LanguageClient, TransportKind } = require('vscode-languageclient/node');
const { Trace } = require('vscode-jsonrpc/node');

const LanguageId = 'yuz';

/** @type {LanguageClient | undefined} */
let client;
/** @type {vscode.OutputChannel | undefined} */
let outputChannel;
let extensionContext;

function resolveServer(config, folder) {
  const isWindows = process.platform === 'win32';
  const exeName = isWindows ? 'yuz.exe' : 'yuz';
  const raw = String(config.get('serverPath') || '').trim();
  const configured = raw ? resolveConfigured(raw, folder, isWindows) : undefined;
  if (configured) {
    return configured;
  }
  const candidates = [];
  if (folder) {
    for (const profile of ['release', 'debug']) {
      candidates.push(path.join(folder.uri.fsPath, 'target', profile, exeName));
    }
  }
  candidates.push(exeName);
  for (const candidate of candidates) {
    if (supportsLsp(candidate)) {
      return candidate;
    }
  }
  return exeName;
}

function resolveConfigured(raw, folder, isWindows) {
  let value = raw;
  const hasSeparator = value.includes('/') || value.includes('\\') || value.startsWith('.');
  if (hasSeparator && !path.isAbsolute(value) && folder) {
    value = path.resolve(folder.uri.fsPath, value);
  }
  if (hasSeparator || path.isAbsolute(value)) {
    return exists(value) ? value : exists(value + '.exe') ? value + '.exe' : value;
  }
  if (isWindows && !path.extname(value)) {
    return value + '.exe';
  }
  return value;
}

function supportsLsp(command) {
  try {
    const result = cp.spawnSync(command, ['--help'], {
      encoding: 'utf8',
      timeout: 4000,
      windowsHide: true,
    });
    const output = `${result.stdout || ''}\n${result.stderr || ''}`;
    return /(^|\s)lsp(\s|$)/.test(output);
  } catch {
    return false;
  }
}

function exists(file) {
  try {
    return fs.existsSync(file) && fs.statSync(file).isFile();
  } catch {
    return false;
  }
}

function activeFolder() {
  const editor = vscode.window.activeTextEditor;
  if (editor && editor.document.uri.scheme === 'file') {
    return vscode.workspace.getWorkspaceFolder(editor.document.uri) || vscode.workspace.workspaceFolders?.[0];
  }
  return vscode.workspace.workspaceFolders?.[0];
}

async function startClient() {
  const config = vscode.workspace.getConfiguration('yuz');
  const folder = activeFolder();
  const command = resolveServer(config, folder);
  const trace = config.get('trace.server') || 'off';

  outputChannel?.appendLine(`[client] starting: ${command} lsp`);
  const serverOptions = {
    command,
    args: ['lsp'],
    transport: TransportKind.stdio,
    options: {
      cwd: folder ? folder.uri.fsPath : undefined,
    },
  };
  const clientOptions = {
    documentSelector: [{ scheme: 'file', language: LanguageId }],
    outputChannel,
    traceOutputChannel: trace === 'off' ? undefined : outputChannel,
    initializationOptions: {},
  };

  const nextClient = new LanguageClient('yuz', 'Yuz Language Server', serverOptions, clientOptions);
  try {
    await nextClient.start();
  } catch (error) {
    outputChannel?.appendLine(`[client] failed to start: ${error && error.stack ? error.stack : error}`);
    vscode.window.showErrorMessage(
      `Yuz language server could not start (${command} lsp): ${error.message || error}. Build yuz or set "yuz.serverPath".`
    );
    return;
  }
  client = nextClient;
  try {
    if (trace === 'messages') {
      await client.setTrace(Trace.Messages);
    } else if (trace === 'verbose') {
      await client.setTrace(Trace.Verbose);
    } else {
      await client.setTrace(Trace.Off);
    }
  } catch (error) {
    outputChannel?.appendLine(`[client] could not set trace: ${error}`);
  }
  outputChannel?.appendLine(`[client] connected using ${command}`);
}

async function stopClient() {
  const current = client;
  client = undefined;
  if (current) {
    try {
      await current.stop();
    } catch {
      // Ignore stop failures while restarting.
    }
  }
}

async function restartClient() {
  await stopClient();
  await startClient();
}

/** @param {vscode.ExtensionContext} context */
async function activate(context) {
  extensionContext = context;
  outputChannel = vscode.window.createOutputChannel('Yuz Language Server', { log: true });
  context.subscriptions.push(outputChannel);

  context.subscriptions.push(
    vscode.commands.registerCommand('yuz.restartServer', async () => {
      await restartClient();
      vscode.window.setStatusBarMessage('Yuz language server restarted', 2500);
    })
  );

  context.subscriptions.push(
    vscode.workspace.onDidChangeConfiguration(async (event) => {
      if (event.affectsConfiguration('yuz.serverPath') || event.affectsConfiguration('yuz.trace.server')) {
        await restartClient();
      }
    })
  );

  await startClient();
}

async function deactivate() {
  await stopClient();
  extensionContext = undefined;
}

module.exports = { activate, deactivate };
