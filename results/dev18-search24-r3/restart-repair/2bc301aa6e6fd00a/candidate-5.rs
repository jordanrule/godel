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
    let full_size = buffer_size as int;
    
    // The key insight: (i + full_size) / full_size = i / full_size + 1
    // So we get:
    // log_entry_alive_value(i, buffer_size) = (i / full_size) % 2 == 0
    // log_entry_alive_value(i + full_size, buffer_size) = ((i / full_size) + 1) % 2 == 0
    
    let q = i / full_size;
    let r = i % full_size;
    
    // i = q * full_size + r
    // i + full_size = (q + 1) * full_size + r
    // Thus:
    // (i / full_size) % 2 = q % 2
    // ((i + full_size) / full_size) % 2 = (q + 1) % 2
    
    reveal(log_entry_alive_value);
    
    assert((q % 2) == 0 <==> ((q + 1) % 2) != 0);
    
    let i_plus_full_size = i + full_size;
    
    // Prove that log_entry_alive_value(i, buffer_size) = (q % 2) == 0
    // and log_entry_alive_value(i + full_size, buffer_size) = ((q + 1) % 2) == 0
    assert(log_entry_alive_value(i, buffer_size) == (q % 2 == 0));
    assert(log_entry_alive_value(i_plus_full_size, buffer_size) == ((q + 1) % 2 == 0));
    
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i_plus_full_size, buffer_size));
}


}
