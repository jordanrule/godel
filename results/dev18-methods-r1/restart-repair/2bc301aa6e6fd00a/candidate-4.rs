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
    let right = (i + (buffer_size as int)) / buffer_size as int;
    
    assert(left % 2 != right % 2) by {
        // Case analysis on whether left is even or odd
        if left % 2 == 0 {
            // If left is even, then right = left + 1 (since we're adding buffer_size)
            // So right is odd, hence left % 2 != right % 2
            assert(right == left + 1);
            assert(right % 2 == 1);
            assert(left % 2 == 0);
        } else {
            // If left is odd, then right = left + 1 (since we're adding buffer_size)
            // So right is even, hence left % 2 != right % 2
            assert(right == left + 1);
            assert(right % 2 == 0);
            assert(left % 2 == 1);
        }
    };
    
    // Since left % 2 != right % 2, we know that (left % 2) == 0 iff (right % 2) != 0
    // This means that log_entry_alive_value(i) != log_entry_alive_value(i + buffer_size)
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
