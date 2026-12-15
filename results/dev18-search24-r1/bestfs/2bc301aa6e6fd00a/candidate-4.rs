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
    let left = log_entry_alive_value(i, buffer_size);
    let right = log_entry_alive_value(i + (buffer_size as int), buffer_size);
    
    assert(left != right) by {
        // Case analysis on whether i / buffer_size is even or odd
        if (i / buffer_size as int) % 2 == 0 {
            // left = true since (i / buffer_size) % 2 == 0
            // right = false because (i / buffer_size + 1) % 2 == 1
            assert(left == true);
            assert(right == false);
            assert(left != right);
        } else {
            // left = false since (i / buffer_size) % 2 == 1
            // right = true because (i / buffer_size + 1) % 2 == 0
            assert(left == false);
            assert(right == true);
            assert(left != right);
        }
    }
}


}
