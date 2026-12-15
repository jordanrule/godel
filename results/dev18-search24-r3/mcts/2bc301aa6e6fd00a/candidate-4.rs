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
    let offset = buffer_size as int;
    let logical1 = i;
    let logical2 = i + offset;
    
    // The alive value depends on (logical / buffer_size) % 2
    // For logical1: (i / buffer_size) % 2
    // For logical2: ((i + buffer_size) / buffer_size) % 2
    
    // We know that (i + buffer_size) / buffer_size = i / buffer_size + 1
    // So we're comparing (i / buffer_size) % 2 vs (i / buffer_size + 1) % 2
    // These differ if and only if (i / buffer_size) % 2 == 0 and (i / buffer_size + 1) % 2 == 1
    // Which is equivalent to (i / buffer_size) being even.
    
    let q1 = logical1 / offset;
    let q2 = logical2 / offset;
    
    assert(q2 == q1 + 1);
    
    // Now we analyze the parity of q1 and q2
    // q2 = q1 + 1, so they have different parity
    // Therefore (q1 % 2) != (q2 % 2)
    
    assert((q1 % 2) != (q2 % 2));
    
    // This means the alive values differ
    assert(log_entry_alive_value(logical1, buffer_size) != log_entry_alive_value(logical2, buffer_size));
}


}
