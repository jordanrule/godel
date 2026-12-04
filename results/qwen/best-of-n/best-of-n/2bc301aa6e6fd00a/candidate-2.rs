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
    let a = i / buffer_size as int;
    let b = (i + buffer_size as int) / buffer_size as int;
    let c = buffer_size as int;
    
    // We want to show that (a % 2) != (b % 2)
    // Since b = a + 1, we have b % 2 = (a + 1) % 2
    // So we need to show that a % 2 != (a + 1) % 2
    
    // Case analysis on a % 2:
    // If a % 2 == 0, then (a + 1) % 2 == 1
    // If a % 2 == 1, then (a + 1) % 2 == 0
    
    // Prove that (a + 1) % 2 != a % 2
    assert((a % 2) != ((a + 1) % 2));
    
    // Now we can conclude that the alive values differ
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
