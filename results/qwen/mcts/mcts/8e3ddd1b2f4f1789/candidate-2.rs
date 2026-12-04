use vstd::prelude::*;

fn main() {}
pub type LogicalLogIdx = int;
pub type LogIdx = nat;

verus!{

// File: constants.rs
pub open const LOG_SIZE: usize = 512 * 1024;

// File: spec/cyclicbuffer.rs
/// converts the logical to the physical log index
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

proof fn log_entry_alive_equiv_helper(
    alive_bits: Map<LogIdx, bool>,
    buffer_size: nat,
    i: int,
)
    requires
        buffer_size == LOG_SIZE,
        forall|k: nat| k < buffer_size <==> alive_bits.contains_key(k),
    ensures
        log_entry_is_alive(alive_bits, i, buffer_size) == log_entry_is_alive(alive_bits, add_buffersize(i, buffer_size), buffer_size),
{
    reveal(log_entry_is_alive);
    reveal(log_entry_idx);
    reveal(log_entry_alive_value);
    reveal(add_buffersize);
    let phys_id = log_entry_idx(i, buffer_size);
    let val = log_entry_alive_value(i, buffer_size);
    assert(log_entry_is_alive(alive_bits, i, buffer_size) == (alive_bits[phys_id] == val));
    assert(log_entry_is_alive(alive_bits, add_buffersize(i, buffer_size), buffer_size) == (alive_bits[phys_id] == val));
}

proof fn log_entry_alive_wrap_around_helper(
    alive_bits: Map<LogIdx, bool>,
    buffer_size: nat,
    low: nat,
    high: nat,
)
    requires
        buffer_size == LOG_SIZE,
        forall|i: nat| i < buffer_size <==> alive_bits.contains_key(i),
        low <= high <= low + buffer_size,
        forall|i: int|
            low <= i < high ==> !#[trigger] log_entry_is_alive( alive_bits, add_buffersize(i, buffer_size), buffer_size),
    ensures
        forall|i: int|
            low + buffer_size <= i < high + buffer_size ==> !#[trigger] log_entry_is_alive( alive_bits, i, buffer_size),
{
    assert forall|i: int| low + buffer_size <= i < high + buffer_size implies #[trigger] !log_entry_is_alive(alive_bits, i, buffer_size) by {
        let j = i - buffer_size;
        assert(low <= j < high) by {
            reveal(log_entry_idx);
            reveal(log_entry_alive_value);
            reveal(add_buffersize);
            assert(j >= low) by {
                assert(low + buffer_size <= i);
                assert(j == i - buffer_size);
            }
            assert(j < high) by {
                assert(i < high + buffer_size);
                assert(j == i - buffer_size);
            }
        }
        log_entry_alive_equiv_helper(alive_bits, buffer_size, j);
        assert(!log_entry_is_alive(alive_bits, add_buffersize(j, buffer_size), buffer_size)) by {
            reveal(log_entry_is_alive);
            reveal(log_entry_idx);
            reveal(log_entry_alive_value);
            reveal(add_buffersize);
            let phys_id = log_entry_idx(j, buffer_size);
            let val = log_entry_alive_value(j, buffer_size);
            assert(log_entry_is_alive(alive_bits, add_buffersize(j, buffer_size), buffer_size) == (alive_bits[phys_id] == val));
        }
        assert(!log_entry_is_alive(alive_bits, i, buffer_size)) by {
            reveal(log_entry_is_alive);
            reveal(log_entry_idx);
            reveal(log_entry_alive_value);
            let phys_id = log_entry_idx(i, buffer_size);
            let val = log_entry_alive_value(i, buffer_size);
            assert(phys_id == log_entry_idx(j, buffer_size));
            assert(val == log_entry_alive_value(j, buffer_size));
            assert(alive_bits[phys_id] == alive_bits[log_entry_idx(j, buffer_size)]);
        }
    }
}

}
