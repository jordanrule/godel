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
    
    // The value depends on (logical / buffer_size) % 2
    // For logical1: (i / buffer_size) % 2
    // For logical2: ((i + buffer_size) / buffer_size) % 2 = (i / buffer_size + 1) % 2
    
    let quotient1 = logical1 / offset;
    let quotient2 = logical2 / offset;
    
    // Since logical2 = logical1 + buffer_size, we have:
    // quotient2 = (logical1 + buffer_size) / buffer_size = quotient1 + 1
    
    assert(quotient2 == quotient1 + 1);
    
    // So the parity differs: (quotient1 % 2) != (quotient2 % 2)
    assert(quotient1 % 2 != quotient2 % 2);
    
    // Therefore, the alive value changes
    assert(log_entry_alive_value(logical1, buffer_size) != log_entry_alive_value(logical2, buffer_size));
}


}
