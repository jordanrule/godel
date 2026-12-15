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
    
    let logical1 = i;
    let logical2 = i + (buffer_size as int);
    
    let quotient1 = logical1 / buffer_size as int;
    let quotient2 = logical2 / buffer_size as int;
    
    let remainder1 = logical1 % buffer_size as int;
    let remainder2 = logical2 % buffer_size as int;
    
    // Since logical2 = logical1 + buffer_size, we have:
    // quotient2 = (logical1 + buffer_size) / buffer_size = quotient1 + 1
    // remainder2 = (logical1 + buffer_size) % buffer_size = remainder1
    
    assert(quotient2 == quotient1 + 1);
    assert(remainder2 == remainder1);
    
    // Now compute the alive values:
    let alive1 = (quotient1 % 2) == 0;
    let alive2 = (quotient2 % 2) == 0;
    
    // Since quotient2 = quotient1 + 1, we have:
    // quotient1 % 2 == 0  =>  quotient2 % 2 == 1
    // quotient1 % 2 == 1  =>  quotient2 % 2 == 0
    //
    // So alive1 != alive2
    
    assert(alive1 != alive2);
    
    // Therefore:
    assert(log_entry_alive_value(logical1, buffer_size) != log_entry_alive_value(logical2, buffer_size));
}


}
