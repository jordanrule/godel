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

proof fn log_entry_alive_value_eq_helper(
    j: int,
    i: int,
    buffer_size: nat,
) requires
    i == j + buffer_size,
    buffer_size == LOG_SIZE,
    0 < buffer_size,
ensures
    log_entry_alive_value(j + buffer_size, buffer_size) == log_entry_alive_value(j, buffer_size),
{
    let a = j / buffer_size as int;
    let b = (j + buffer_size) / buffer_size as int;
    assert(b == a + 1) by {
        reveal(vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish);
        assert((j + buffer_size) % buffer_size as int == j % buffer_size as int) by {
            vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(buffer_size as int, buffer_size as int);
        }
        assert((j + buffer_size) / buffer_size as int == j / buffer_size as int + 1);
    }
    assert(((j + buffer_size) / buffer_size as int) % 2 == (j / buffer_size as int) % 2);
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
    assert forall|i: int|
        low + buffer_size <= i < high + buffer_size ==> !#[trigger] log_entry_is_alive( alive_bits, i, buffer_size) by {
        let j = i - buffer_size;
        assert(low <= j < high) by {
            assert(j >= low + buffer_size - buffer_size);
            assert(j < high + buffer_size - buffer_size);
        }
        assert(!log_entry_is_alive(alive_bits, add_buffersize(j, buffer_size), buffer_size)) by {
            assert(low <= j < high);
            assert forall|k: int| low <= k < high ==> !log_entry_is_alive(alive_bits, add_buffersize(k, buffer_size), buffer_size);
        }
        assert(log_entry_is_alive(alive_bits, add_buffersize(j, buffer_size), buffer_size) <==> log_entry_is_alive(alive_bits, i, buffer_size)) by {
            assert(log_entry_alive_value(add_buffersize(j, buffer_size), buffer_size) == log_entry_alive_value(i, buffer_size)) by {
                log_entry_alive_value_eq_helper(j, i, buffer_size);
            }
            assert(log_entry_idx(add_buffersize(j, buffer_size), buffer_size) == log_entry_idx(i, buffer_size));
        }
        assert(!log_entry_is_alive(alive_bits, i, buffer_size));
    }
}

}
