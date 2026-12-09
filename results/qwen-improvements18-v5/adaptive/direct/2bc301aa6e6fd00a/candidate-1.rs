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
    let a = log_entry_alive_value(i, buffer_size);
    let b = log_entry_alive_value(i + (buffer_size as int), buffer_size);
    
    // We need to show that a != b
    // By definition:
    // a = ((i / buffer_size as int) % 2) == 0
    // b = (((i + buffer_size as int) / buffer_size as int) % 2) == 0
    
    // Since (i + buffer_size) / buffer_size = i / buffer_size + 1, we have:
    // b = (((i / buffer_size as int) + 1) % 2) == 0
    
    // If a is true, then (i / buffer_size as int) % 2 == 0, so (i / buffer_size as int) is even.
    // Then (i / buffer_size as int) + 1 is odd, so ((i / buffer_size as int) + 1) % 2 == 1.
    // Thus b is false (because b = 1 == 0 is false).
    
    // Similarly, if a is false, then (i / buffer_size as int) % 2 == 1, so (i / buffer_size as int) is odd.
    // Then (i / buffer_size as int) + 1 is even, so ((i / buffer_size as int) + 1) % 2 == 0.
    // Thus b is true.
    
    // So a and b are always different.
    
    assert(a == (i / buffer_size as int) % 2 == 0);
    assert(b == ((i + buffer_size as int) / buffer_size as int) % 2 == 0);
    assert((i + buffer_size as int) / buffer_size as int == i / buffer_size as int + 1);
    
    // Case analysis on whether i / buffer_size as int is even or odd
    assert forall|k: int| k >= 0 && k % 2 == 0 ==> (k + 1) % 2 == 1 by {
        assert((k + 1) % 2 == 1);
    }
    
    assert forall|k: int| k >= 0 && k % 2 == 1 ==> (k + 1) % 2 == 0 by {
        assert((k + 1) % 2 == 0);
    }
    
    // Now we can conclude that a != b
    assert(a != b);
}


}
