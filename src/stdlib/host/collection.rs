//! Snapshot algorithms. Bridges own value copying and language callback calls.
use super::HostFailure;

pub(crate) fn any<T, E>(
    values: &[T],
    mut predicate: impl FnMut(&T) -> Result<bool, E>,
) -> Result<bool, E> {
    for value in values {
        if predicate(value)? {
            return Ok(true);
        }
    }
    Ok(false)
}
pub(crate) fn all<T, E>(
    values: &[T],
    mut predicate: impl FnMut(&T) -> Result<bool, E>,
) -> Result<bool, E> {
    for value in values {
        if !predicate(value)? {
            return Ok(false);
        }
    }
    Ok(true)
}
pub(crate) fn find_index<T, E>(
    values: &[T],
    mut predicate: impl FnMut(&T) -> Result<bool, E>,
) -> Result<Option<usize>, E> {
    for (index, value) in values.iter().enumerate() {
        if predicate(value)? {
            return Ok(Some(index));
        }
    }
    Ok(None)
}
pub(crate) fn fold<T, U, E>(
    values: &[T],
    mut seed: U,
    mut step: impl FnMut(U, &T) -> Result<U, E>,
) -> Result<U, E> {
    for value in values {
        seed = step(seed, value)?;
    }
    Ok(seed)
}

pub(crate) enum SortFailure<E> {
    Host(HostFailure),
    Callback(E),
}
/// Stable bottom-up merge of indices. Original values are never moved or mutated
/// while comparisons execute; an Error discards only temporary index storage.
pub(crate) fn sorted_indices<E>(
    len: usize,
    less: impl FnMut(usize, usize) -> Result<bool, E>,
) -> Result<Vec<usize>, SortFailure<E>> {
    sorted_indices_with(len, less, |values, len| {
        values
            .try_reserve_exact(len)
            .map_err(HostFailure::allocation)
    })
}
fn sorted_indices_with<E>(
    len: usize,
    mut less: impl FnMut(usize, usize) -> Result<bool, E>,
    mut reserve: impl FnMut(&mut Vec<usize>, usize) -> Result<(), HostFailure>,
) -> Result<Vec<usize>, SortFailure<E>> {
    let mut source = Vec::new();
    reserve(&mut source, len).map_err(SortFailure::Host)?;
    source.extend(0..len);
    if len < 2 {
        return Ok(source);
    }
    let mut target = Vec::new();
    reserve(&mut target, len).map_err(SortFailure::Host)?;
    target.extend(0..len);
    let mut width = 1usize;
    while width < len {
        let mut start = 0usize;
        while start < len {
            let mid = start.saturating_add(width).min(len);
            let end = mid.saturating_add(width).min(len);
            let (mut left, mut right) = (start, mid);
            for slot in &mut target[start..end] {
                if right < end
                    && (left == mid
                        || less(source[right], source[left]).map_err(SortFailure::Callback)?)
                {
                    *slot = source[right];
                    right += 1;
                } else {
                    *slot = source[left];
                    left += 1;
                }
            }
            start = end;
        }
        std::mem::swap(&mut source, &mut target);
        width = width.checked_mul(2).unwrap_or(len);
    }
    Ok(source)
}

/// Move the owned snapshot into sorted order without another result allocation
/// or per-element clone after comparator side effects. `take` installs a benign
/// placeholder; no callback can observe the temporary holes.
pub(crate) fn apply_order<T>(
    values: &mut [T],
    order: &mut [usize],
    mut take: impl FnMut(&mut T) -> T,
) -> Result<(), HostFailure> {
    let len = values.len();
    if len != order.len() || order.iter().any(|index| *index >= len) {
        return Err(HostFailure::Diagnostic(
            "invalid sort permutation range".into(),
        ));
    }
    if len == 0 {
        return Ok(());
    }
    len.checked_mul(2)
        .ok_or_else(|| HostFailure::Diagnostic("sort permutation arithmetic overflow".into()))?;
    // Allocation-free bijection validation; remove temporary markers on failure
    // as well as success, before touching a single language value.
    for at in 0..len {
        let index = order[at] % len;
        if order[index] >= len {
            for index in order.iter_mut() {
                if *index >= len {
                    *index -= len;
                }
            }
            return Err(HostFailure::Diagnostic(
                "duplicate sort permutation index".into(),
            ));
        }
        order[index] += len;
    }
    for index in order.iter_mut() {
        *index -= len;
    }
    for start in 0..len {
        if order[start] == start {
            continue;
        }
        let held = take(&mut values[start]);
        let mut cursor = start;
        loop {
            let next = order[cursor];
            order[cursor] = cursor;
            if next == start {
                values[cursor] = held;
                break;
            }
            values[cursor] = take(&mut values[next]);
            cursor = next;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn predicates_short_circuit_and_empty_collections_are_defined() {
        assert_eq!(any::<i32, ()>(&[], |_| unreachable!()), Ok(false));
        assert_eq!(all::<i32, ()>(&[], |_| unreachable!()), Ok(true));
        assert_eq!(find_index::<i32, ()>(&[], |_| unreachable!()), Ok(None));
        let mut visited = Vec::new();
        assert_eq!(
            any(&[1, 2, 3], |value| {
                visited.push(*value);
                Ok::<_, ()>(*value == 2)
            }),
            Ok(true)
        );
        assert_eq!(visited, vec![1, 2]);
        assert_eq!(
            fold(&[1, 2, 3], 0, |seed, value| Ok::<_, ()>(seed + value)),
            Ok(6)
        );
        assert_eq!(fold::<i32, _, ()>(&[], 7, |_, _| unreachable!()), Ok(7));
        assert_eq!(any(&[1], |_| Err::<bool, _>("error")), Err("error"));
    }
    #[test]
    fn sorting_is_stable_and_propagates_callback_errors() {
        let values = [(2, 'a'), (1, 'b'), (2, 'c'), (1, 'd'), (0, 'e')];
        let order = sorted_indices(values.len(), |a, b| Ok::<_, ()>(values[a].0 < values[b].0))
            .ok()
            .unwrap();
        assert_eq!(order, vec![4, 1, 3, 0, 2]);
        assert!(matches!(
            sorted_indices(2, |_, _| Err::<bool, _>("error")),
            Err(SortFailure::Callback("error"))
        ));
        assert_eq!(
            sorted_indices::<()>(0, |_, _| unreachable!()).ok(),
            Some(Vec::new())
        );
        assert_eq!(
            sorted_indices::<()>(1, |_, _| unreachable!()).ok(),
            Some(vec![0])
        );
        // An inconsistent comparator cannot loop forever or corrupt indices.
        let order = sorted_indices(7, |_, _| Ok::<_, ()>(true)).ok().unwrap();
        let mut permutation = order;
        permutation.sort_unstable();
        assert_eq!(permutation, (0..7).collect::<Vec<_>>());
    }
}

#[cfg(test)]
mod allocation_tests {
    use super::*;
    #[test]
    fn failed_sort_buffer_reserve_never_invokes_comparator() {
        let mut allocations = 0;
        let mut comparisons = 0;
        let error = sorted_indices_with(
            4,
            |_, _| {
                comparisons += 1;
                Ok::<_, ()>(false)
            },
            |values, len| {
                allocations += 1;
                if allocations == 2 {
                    return Err(HostFailure::Diagnostic("injected reserve failure".into()));
                }
                values
                    .try_reserve_exact(len)
                    .map_err(HostFailure::allocation)
            },
        );
        assert!(matches!(
            error,
            Err(SortFailure::Host(HostFailure::Diagnostic(_)))
        ));
        assert_eq!(allocations, 2);
        assert_eq!(comparisons, 0);
    }
    #[test]
    fn comparator_failure_is_not_replayed() {
        let mut comparisons = 0;
        let error = sorted_indices(4, |_, _| {
            comparisons += 1;
            Err::<bool, _>("first comparison")
        });
        assert!(matches!(
            error,
            Err(SortFailure::Callback("first comparison"))
        ));
        assert_eq!(comparisons, 1);
    }
    #[test]
    fn applying_a_valid_permutation_moves_each_owned_value_once() {
        let mut values = vec![
            "a".to_owned(),
            "b".to_owned(),
            "c".to_owned(),
            "d".to_owned(),
        ];
        let mut order = vec![2, 0, 1, 3];
        let mut moves = 0;
        apply_order(&mut values, &mut order, |value| {
            moves += 1;
            std::mem::take(value)
        })
        .unwrap();
        assert_eq!(values, vec!["c", "a", "b", "d"]);
        assert_eq!(order, vec![0, 1, 2, 3]);
        assert_eq!(moves, 3);
        let mut values = vec![0, 1, 2, 3];
        let mut order = vec![1, 0, 3, 2];
        apply_order(&mut values, &mut order, |value| {
            std::mem::replace(value, -1)
        })
        .unwrap();
        assert_eq!(values, vec![1, 0, 3, 2]);
    }
    #[test]
    fn malformed_order_is_rejected_before_values_are_touched() {
        for mut order in [vec![0, 0, 2], vec![0, 3, 1], vec![0, 1]] {
            let original_order = order.clone();
            let mut values = vec![0, 1, 2];
            assert!(
                apply_order(&mut values, &mut order, |_| panic!(
                    "must validate before moving"
                ))
                .is_err()
            );
            assert_eq!(values, vec![0, 1, 2]);
            assert_eq!(order, original_order);
        }
    }
}
