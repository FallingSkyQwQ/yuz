//! Managed collection callback state machines. Snapshots, callback results,
//! sort buffers and final Lists carry receipts; callbacks run on normal VM frames.
use super::*;
use crate::stdlib::HostCall;
use crate::vm::ir::{CallableParameter, CallableType, ValueType};

struct ValuesBuffer {
    values: Vec<Value>,
    receipt: Receipt,
}
impl ValuesBuffer {
    fn allocate(budget: &mut Budget, len: usize, span: Span) -> Result<Self, Diagnostic> {
        let (values, receipt) = budget.values(len, span)?;
        Ok(Self { values, receipt })
    }
    fn snapshot(budget: &mut Budget, value: &Value, span: Span) -> Result<Self, Diagnostic> {
        let (storage, start, len) = collection(value)
            .ok_or_else(|| error("collection builtin requires a collection", span))?;
        let mut buffer = Self::allocate(budget, len, span)?;
        let data = storage
            .try_borrow()
            .map_err(|_| error("collection backing is borrowed", span))?;
        let end = start
            .checked_add(len)
            .ok_or_else(|| error("collection snapshot offset overflow", span))?;
        let source = data
            .get(start..end)
            .ok_or_else(|| error("invalid collection snapshot backing", span))?;
        for item in source {
            buffer.values.push(budget.copy(item, span)?);
        }
        Ok(buffer)
    }
    fn len(&self) -> usize {
        self.values.len()
    }
    fn wrap(self, budget: &mut Budget, span: Span) -> Result<Value, Diagnostic> {
        let Self { values, receipt } = self;
        let storage = Rc::new(HeapStorage {
            data: RefCell::new(values),
            _receipt: receipt,
        });
        budget.list(storage, span)
    }
}

struct IndexBuffer {
    indices: Vec<usize>,
    _receipt: Receipt,
}
impl IndexBuffer {
    fn allocate(budget: &mut Budget, len: usize, span: Span) -> Result<Self, Diagnostic> {
        let bytes = len
            .checked_mul(size_of::<usize>())
            .ok_or_else(|| error("sort index allocation overflow", span))?;
        let mut receipt = Receipt::reserve(&budget.stats, bytes, budget.limits.heap_bytes, span)?;
        let mut indices = Vec::new();
        indices
            .try_reserve_exact(len)
            .map_err(|_| error("sort index allocation failed", span))?;
        let capacity = indices
            .capacity()
            .checked_mul(size_of::<usize>())
            .ok_or_else(|| error("sort index allocation overflow", span))?;
        receipt.resize(capacity, span)?;
        Ok(Self {
            indices,
            _receipt: receipt,
        })
    }
}

pub(super) struct CallbackArgs {
    pub(super) first: Value,
    pub(super) second: Option<Value>,
}
pub(super) enum CallbackStep {
    Call(CallbackArgs),
    Done(Value),
}

pub(super) struct HostOperation {
    pub(super) dst: Register,
    pub(super) span: Span,
    pub(super) callback: Value,
    pub(super) expected: CallableType,
    state: OperationState,
}

struct PredicateState {
    values: ValuesBuffer,
    index: usize,
}
struct FoldState {
    values: ValuesBuffer,
    seed: Option<Value>,
    index: usize,
}
struct MapState {
    values: ValuesBuffer,
    results: Option<ValuesBuffer>,
    index: usize,
}
struct FilterState {
    values: ValuesBuffer,
    results: Option<ValuesBuffer>,
    index: usize,
}
#[derive(Clone, Copy)]
enum SortPhase {
    Start,
    Choose,
    Await,
    Done,
}
struct SortedState {
    values: Option<ValuesBuffer>,
    source: IndexBuffer,
    target: Option<IndexBuffer>,
    width: usize,
    start: usize,
    mid: usize,
    end: usize,
    left: usize,
    right: usize,
    slot: usize,
    phase: SortPhase,
}
enum OperationState {
    Any(PredicateState),
    All(PredicateState),
    Find(PredicateState),
    Fold(FoldState),
    Sorted(SortedState),
    Map(MapState),
    Filter(FilterState),
}

fn callable_type(params: Vec<ValueType>, return_type: ValueType) -> CallableType {
    CallableType {
        params: params
            .into_iter()
            .map(|ty| CallableParameter { ty, mutable: false })
            .collect(),
        return_type: Box::new(return_type),
        throws: true,
    }
}

fn collection_element(ty: &ValueType, span: Span) -> Result<ValueType, Diagnostic> {
    ty.element()
        .cloned()
        .ok_or_else(|| error("collection callback requires a List, Array or View", span))
}

impl HostOperation {
    pub(super) fn from_host_call(
        call: HostCall,
        args: &[Value],
        arg_types: &[ValueType],
        dst: Register,
        span: Span,
        budget: &mut Budget,
    ) -> Result<Self, Diagnostic> {
        if args.iter().any(|value| matches!(value, Value::Place(_))) {
            return Err(error(
                "host call requires values, not reference/location handles",
                span,
            ));
        }
        let contract = call.contract();
        let callback_index = contract
            .callback_argument()
            .ok_or_else(|| error("host call does not accept a callback", span))?;
        let collection_type = arg_types
            .first()
            .ok_or_else(|| error("collection callback requires a collection", span))?;
        let element = collection_element(collection_type, span)?;
        let expected = match call {
            HostCall::CollectionAny | HostCall::CollectionAll | HostCall::CollectionFind => {
                callable_type(vec![element], ValueType::Bool)
            }
            HostCall::CollectionSorted => {
                callable_type(vec![element.clone(), element], ValueType::Bool)
            }
            HostCall::CollectionFold => {
                let seed = arg_types
                    .get(1)
                    .cloned()
                    .ok_or_else(|| error("collection fold requires a seed", span))?;
                callable_type(vec![seed.clone(), element], seed)
            }
            _ => return Err(error("host call does not accept a callback", span)),
        };
        let values = ValuesBuffer::snapshot(budget, &args[0], span)?;
        let callback = args
            .get(callback_index)
            .cloned()
            .ok_or_else(|| error("missing collection callback argument", span))?;
        let Value::Function(callable) = &callback else {
            return Err(error("collection builtin requires a callable", span));
        };
        if !crate::vm::ir::callable_compatible(&callable.signature, &expected) {
            return Err(error(
                "collection callback signature/type/ref mode mismatch",
                span,
            ));
        }
        let state = match call {
            HostCall::CollectionAny => OperationState::Any(PredicateState { values, index: 0 }),
            HostCall::CollectionAll => OperationState::All(PredicateState { values, index: 0 }),
            HostCall::CollectionFind => OperationState::Find(PredicateState { values, index: 0 }),
            HostCall::CollectionFold => {
                let seed = budget.copy(
                    args.get(1)
                        .ok_or_else(|| error("collection fold requires a seed", span))?,
                    span,
                )?;
                OperationState::Fold(FoldState {
                    values,
                    seed: Some(seed),
                    index: 0,
                })
            }
            HostCall::CollectionSorted => {
                let len = values.len();
                let mut source = IndexBuffer::allocate(budget, len, span)?;
                source.indices.extend(0..len);
                if len < 2 {
                    OperationState::Sorted(SortedState {
                        values: Some(values),
                        source,
                        target: None,
                        width: 1,
                        start: 0,
                        mid: 0,
                        end: 0,
                        left: 0,
                        right: 0,
                        slot: 0,
                        phase: SortPhase::Done,
                    })
                } else {
                    let mut target = IndexBuffer::allocate(budget, len, span)?;
                    target.indices.resize(len, 0);
                    OperationState::Sorted(SortedState {
                        values: Some(values),
                        source,
                        target: Some(target),
                        width: 1,
                        start: 0,
                        mid: 0,
                        end: 0,
                        left: 0,
                        right: 0,
                        slot: 0,
                        phase: SortPhase::Start,
                    })
                }
            }
            _ => unreachable!("collection callback contract"),
        };
        Ok(Self {
            dst,
            span,
            callback,
            expected,
            state,
        })
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn from_map_filter(
        filter: bool,
        base: &Value,
        callback: &Value,
        base_type: &ValueType,
        result_type: &ValueType,
        dst: Register,
        span: Span,
        budget: &mut Budget,
    ) -> Result<Self, Diagnostic> {
        if matches!(base, Value::Place(_)) || matches!(callback, Value::Place(_)) {
            return Err(error(
                "map/filter requires values, not reference/location handles",
                span,
            ));
        }
        let element = collection_element(base_type, span)?;
        let return_type = if filter {
            ValueType::Bool
        } else {
            let ValueType::List { element } = result_type else {
                return Err(error("map destination must be List", span));
            };
            (**element).clone()
        };
        let expected = callable_type(vec![element], return_type);
        let Value::Function(callable) = callback else {
            return Err(error("map/filter require a function callback", span));
        };
        let callback_signature = callable.signature.clone();
        let values = ValuesBuffer::snapshot(budget, base, span)?;
        if !crate::vm::ir::callable_compatible(&callback_signature, &expected) {
            return Err(error(
                "map/filter callback signature/type/ref mode mismatch",
                span,
            ));
        }
        let results = ValuesBuffer::allocate(budget, values.len(), span)?;
        let state = if filter {
            OperationState::Filter(FilterState {
                values,
                results: Some(results),
                index: 0,
            })
        } else {
            OperationState::Map(MapState {
                values,
                results: Some(results),
                index: 0,
            })
        };
        Ok(Self {
            dst,
            span,
            callback: callback.clone(),
            expected,
            state,
        })
    }

    pub(super) fn advance(
        &mut self,
        incoming: Option<Value>,
        budget: &mut Budget,
    ) -> Result<CallbackStep, Diagnostic> {
        let span = self.span;
        match &mut self.state {
            OperationState::Any(state) => advance_predicate(state, incoming, false, budget, span),
            OperationState::All(state) => advance_predicate(state, incoming, true, budget, span),
            OperationState::Find(state) => {
                if let Some(result) = incoming {
                    let Value::Bool(found) = result else {
                        return Err(error(
                            "collection predicate/comparator must return bool",
                            span,
                        ));
                    };
                    if found {
                        let index = state.index;
                        let value = std::mem::replace(&mut state.values.values[index], Value::Unit);
                        return Ok(CallbackStep::Done(value));
                    }
                    state.index += 1;
                }
                if state.index >= state.values.len() {
                    return Ok(CallbackStep::Done(Value::Null));
                }
                let index = state.index;
                let value = budget.copy(&state.values.values[index], span)?;
                Ok(CallbackStep::Call(CallbackArgs {
                    first: value,
                    second: None,
                }))
            }
            OperationState::Fold(state) => {
                if let Some(result) = incoming {
                    state.seed = Some(result);
                    state.index += 1;
                }
                if state.index >= state.values.len() {
                    let seed = state
                        .seed
                        .take()
                        .ok_or_else(|| error("collection fold seed is unavailable", span))?;
                    return Ok(CallbackStep::Done(seed));
                }
                let seed = state
                    .seed
                    .take()
                    .ok_or_else(|| error("collection fold seed is unavailable", span))?;
                let index = state.index;
                let value = budget.copy(&state.values.values[index], span)?;
                Ok(CallbackStep::Call(CallbackArgs {
                    first: seed,
                    second: Some(value),
                }))
            }
            OperationState::Sorted(state) => advance_sorted(state, incoming, budget, span),
            OperationState::Map(state) => {
                if let Some(result) = incoming {
                    let results = state
                        .results
                        .as_mut()
                        .ok_or_else(|| error("map results are unavailable", span))?;
                    results.values.push(result);
                    state.index += 1;
                }
                if state.index >= state.values.len() {
                    let results = state
                        .results
                        .take()
                        .ok_or_else(|| error("map results are unavailable", span))?;
                    return Ok(CallbackStep::Done(results.wrap(budget, span)?));
                }
                let index = state.index;
                let value = std::mem::replace(&mut state.values.values[index], Value::Unit);
                Ok(CallbackStep::Call(CallbackArgs {
                    first: value,
                    second: None,
                }))
            }
            OperationState::Filter(state) => {
                if let Some(result) = incoming {
                    let Value::Bool(keep) = result else {
                        return Err(error("filter callback must return bool", span));
                    };
                    let index = state.index;
                    let value = std::mem::replace(&mut state.values.values[index], Value::Unit);
                    if keep {
                        let results = state
                            .results
                            .as_mut()
                            .ok_or_else(|| error("filter results are unavailable", span))?;
                        results.values.push(value);
                    }
                    state.index += 1;
                }
                if state.index >= state.values.len() {
                    let results = state
                        .results
                        .take()
                        .ok_or_else(|| error("filter results are unavailable", span))?;
                    return Ok(CallbackStep::Done(results.wrap(budget, span)?));
                }
                let index = state.index;
                let value = budget.copy(&state.values.values[index], span)?;
                Ok(CallbackStep::Call(CallbackArgs {
                    first: value,
                    second: None,
                }))
            }
        }
    }
}

fn advance_predicate(
    state: &mut PredicateState,
    incoming: Option<Value>,
    all: bool,
    budget: &mut Budget,
    span: Span,
) -> Result<CallbackStep, Diagnostic> {
    if let Some(result) = incoming {
        let Value::Bool(matched) = result else {
            return Err(error(
                "collection predicate/comparator must return bool",
                span,
            ));
        };
        if matched != all {
            return Ok(CallbackStep::Done(Value::Bool(matched)));
        }
        state.index += 1;
    }
    if state.index >= state.values.len() {
        return Ok(CallbackStep::Done(Value::Bool(all)));
    }
    let index = state.index;
    let value = budget.copy(&state.values.values[index], span)?;
    Ok(CallbackStep::Call(CallbackArgs {
        first: value,
        second: None,
    }))
}

fn advance_sorted(
    state: &mut SortedState,
    mut incoming: Option<Value>,
    budget: &mut Budget,
    span: Span,
) -> Result<CallbackStep, Diagnostic> {
    loop {
        match state.phase {
            SortPhase::Done => {
                let buffer = state
                    .values
                    .take()
                    .ok_or_else(|| error("sorted values are unavailable", span))?;
                let ValuesBuffer {
                    mut values,
                    receipt,
                } = buffer;
                apply_order(&mut values, &mut state.source.indices, span)?;
                let storage = Rc::new(HeapStorage {
                    data: RefCell::new(values),
                    _receipt: receipt,
                });
                return Ok(CallbackStep::Done(budget.list(storage, span)?));
            }
            SortPhase::Start => {
                let len = state
                    .values
                    .as_ref()
                    .map_or(0, |values| values.values.len());
                if state.start >= len {
                    {
                        let target = state
                            .target
                            .as_mut()
                            .ok_or_else(|| error("sort buffer is unavailable", span))?;
                        std::mem::swap(&mut state.source, target);
                    }
                    state.width = state.width.checked_mul(2).unwrap_or(len);
                    state.start = 0;
                    if state.width >= len {
                        state.phase = SortPhase::Done;
                    }
                    continue;
                }
                let mid = state.start.saturating_add(state.width).min(len);
                let end = mid.saturating_add(state.width).min(len);
                state.mid = mid;
                state.end = end;
                state.left = state.start;
                state.right = mid;
                state.slot = state.start;
                state.phase = SortPhase::Choose;
            }
            SortPhase::Choose => {
                if state.slot >= state.end {
                    state.start = state.end;
                    state.phase = SortPhase::Start;
                    continue;
                }
                if state.right >= state.end {
                    let index = state.source.indices[state.left];
                    let slot = state.slot;
                    state
                        .target
                        .as_mut()
                        .ok_or_else(|| error("sort buffer is unavailable", span))?
                        .indices[slot] = index;
                    state.left += 1;
                    state.slot += 1;
                    continue;
                }
                if state.left >= state.mid {
                    let index = state.source.indices[state.right];
                    let slot = state.slot;
                    state
                        .target
                        .as_mut()
                        .ok_or_else(|| error("sort buffer is unavailable", span))?
                        .indices[slot] = index;
                    state.right += 1;
                    state.slot += 1;
                    continue;
                }
                let right_index = state.source.indices[state.right];
                let left_index = state.source.indices[state.left];
                let values = state
                    .values
                    .as_ref()
                    .ok_or_else(|| error("sorted values are unavailable", span))?;
                let first = budget.copy(&values.values[right_index], span)?;
                let second = budget.copy(&values.values[left_index], span)?;
                state.phase = SortPhase::Await;
                return Ok(CallbackStep::Call(CallbackArgs {
                    first,
                    second: Some(second),
                }));
            }
            SortPhase::Await => {
                let Some(result) = incoming.take() else {
                    return Err(error("sort comparator result is unavailable", span));
                };
                let Value::Bool(take_right) = result else {
                    return Err(error(
                        "collection predicate/comparator must return bool",
                        span,
                    ));
                };
                let chosen = if take_right {
                    let index = state.source.indices[state.right];
                    state.right += 1;
                    index
                } else {
                    let index = state.source.indices[state.left];
                    state.left += 1;
                    index
                };
                let slot = state.slot;
                state
                    .target
                    .as_mut()
                    .ok_or_else(|| error("sort buffer is unavailable", span))?
                    .indices[slot] = chosen;
                state.slot += 1;
                state.phase = SortPhase::Choose;
            }
        }
    }
}

fn apply_order(values: &mut [Value], order: &mut [usize], span: Span) -> Result<(), Diagnostic> {
    let len = values.len();
    if len != order.len() || order.iter().any(|index| *index >= len) {
        return Err(error("invalid sort permutation range", span));
    }
    if len == 0 {
        return Ok(());
    }
    len.checked_mul(2)
        .ok_or_else(|| error("sort permutation arithmetic overflow", span))?;
    for at in 0..len {
        let index = order[at] % len;
        if order[index] >= len {
            for index in order.iter_mut() {
                if *index >= len {
                    *index -= len;
                }
            }
            return Err(error("duplicate sort permutation index", span));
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
        let held = std::mem::replace(&mut values[start], Value::Unit);
        let mut cursor = start;
        loop {
            let next = order[cursor];
            order[cursor] = cursor;
            if next == start {
                values[cursor] = held;
                break;
            }
            values[cursor] = std::mem::replace(&mut values[next], Value::Unit);
            cursor = next;
        }
    }
    Ok(())
}
