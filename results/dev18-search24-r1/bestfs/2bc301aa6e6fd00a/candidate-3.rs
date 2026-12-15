use vstd::prelude::*;

fn main() {}

pub type NodeId = nat;
pub type LogicalLogIdx = int;

verus!{

// File: constants.rs
pub open const LOG_SIZE: usize = 512 * 1024;

// File: spec/cyclicbuffer.rs
/// the value the alive but must have for the entry to be alive, this flips on wrap around
pub open spec fn log_entry_alive_value(logical: LogicalLogIdx, buffer_size: nat) -> bool
    recommends
        buffer_size == LOG_SIZE,
{
    ((logical / buffer_size as int) % 2) == 0
}

pub proof fn log_entry_alive_value_wrap_around(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{
    reveal(log_entry_alive_value);
    let left = i / buffer_size as int;
    let right = (i + buffer_size as int) / buffer_size as int;
    assert(left != right ==> left % 2 != right % 2) by {
        // Since (i + buffer_size) / buffer_size = i / buffer_size + 1
        // when i is divisible by buffer_size, or i / buffer_size + 1 if not.
        // In any case, the quotient increases by 1.
        assert(right == left + 1);
        // If left != right, then right = left + 1.
        // So left % 2 != right % 2 because they're consecutive integers.
        assert(left % 2 != right % 2);
    }
    assert(left % 2 != right % 2 ==> log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
