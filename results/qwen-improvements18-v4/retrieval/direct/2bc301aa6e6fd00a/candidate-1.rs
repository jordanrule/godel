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
    
    // We want to show that a != b
    // By definition:
    // a = ((i / buffer_size) % 2) == 0
    // b = (((i + buffer_size) / buffer_size) % 2) == 0
    
    // Simplify the expression for b:
    // (i + buffer_size) / buffer_size = i / buffer_size + 1
    // So b = ((i / buffer_size + 1) % 2) == 0
    
    // Let's denote k = i / buffer_size
    // Then a = (k % 2) == 0
    // And b = ((k + 1) % 2) == 0
    
    // If a is true, then k is even, so k + 1 is odd, so (k + 1) % 2 != 0, so b is false
    // If a is false, then k is odd, so k + 1 is even, so (k + 1) % 2 == 0, so b is true
    
    // Thus a != b always
    
    assert(a == (i / buffer_size as int) % 2 == 0);
    assert(b == (i / buffer_size as int + 1) % 2 == 0);
    
    // Case analysis:
    // If (i / buffer_size) % 2 == 0, then (i / buffer_size + 1) % 2 != 0
    // If (i / buffer_size) % 2 != 0, then (i / buffer_size + 1) % 2 == 0
    
    let k = i / buffer_size as int;
    assert(k % 2 == 0 ==> (k + 1) % 2 != 0);
    assert(k % 2 != 0 ==> (k + 1) % 2 == 0);
    
    // This shows that a != b
    assert(a != b);
}


}
