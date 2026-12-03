use vstd::prelude::*;

pub open spec fn log_entry_idx(logical: LogicalLogIdx, buffer_size: nat) -> LogIdx
    recommends
        buffer_size == LOG_SIZE,
{
    (logical % (buffer_size as int)) as nat
}

/// predicate to check whether a log entry is alive
pub open spec fn log_entry_is_alive(
    alive_bits: Map<LogIdx, bool>,
    logical: LogicalLogIdx,
    buffer_size: nat,
) -> bool
    recommends
        buffer_size == LOG_SIZE,
{
    let phys_id = log_entry_idx(logical, buffer_size);
    alive_bits[phys_id as nat] == log_entry_alive_value(logical, buffer_size)
}

/// the value the alive but must have for the entry to be alive, this flips on wrap around
pub open spec fn log_entry_alive_value(logical: LogicalLogIdx, buffer_size: nat) -> bool
    recommends
        buffer_size == LOG_SIZE,
{
    ((logical / buffer_size as int) % 2) == 0
}

spec fn add_buffersize(i: int, buffer_size: nat) -> int {
    i + buffer_size
}

proof fn log_entry_alive_wrap_around_helper(
    alive_bits: Map<LogIdx, bool>,
    buffer_size: nat,
    low: nat,
    high: nat,
) requires
    buffer_size == LOG_SIZE,
    forall|i: nat| i < buffer_size <==> alive_bits.contains_key(i),
    low <= high <= low + buffer_size,
    forall|i: int|
        low <= i < high ==> !#[trigger] log_entry_is_alive( alive_bits, i, buffer_size),
 ensures
    forall|i: int|
        low + buffer_size <= i < high + buffer_size ==> !#[trigger] log_entry_is_alive( alive_bits, i, buffer_size),
{
    if low < high - buffer_size {
        loop i from low to (buffer_size - 1) {
            !#[trigger] log_entry_is_alive(alive_bits, i, buffer_size)
        }
        loop i from 0 to (high - buffer_size - 1) {
            !#[trigger] log_entry_is_alive(alive_bits, i, buffer_size)
        }
    } else {
        loop i from low to (high - 1) {
            !#[trigger] log_entry_is_alive(alive_bits, i, buffer_size)
        }
    }
}
