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
    
    let left = (i / buffer_size as int) % 2;
    let right = ((i + (buffer_size as int)) / buffer_size as int) % 2;
    
    // Prove that left == 0 and right == 1 (or vice versa)
    assert(left == 0) != (right == 0);
    
    // Since both left and right are nat, we can compare them as booleans
    // by checking if they equal 0 or not
    assert(left % 2 == 0) != (right % 2 == 0);
    
    // The assertion below checks that the two boolean values are different
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
