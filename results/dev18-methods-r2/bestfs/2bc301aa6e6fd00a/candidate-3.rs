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
    let half_size = buffer_size / 2;
    let quotient_i = i / buffer_size as int;
    let quotient_i_plus_size = (i + buffer_size as int) / buffer_size as int;
    
    assert(quotient_i_plus_size == quotient_i + 1);
    
    let remainder_i = i % buffer_size as int;
    let remainder_i_plus_size = (i + buffer_size as int) % buffer_size as int;
    
    assert(remainder_i_plus_size == remainder_i);
    
    let alive_i = (quotient_i % 2) == 0;
    let alive_i_plus_size = (quotient_i_plus_size % 2) == 0;
    
    assert(alive_i != alive_i_plus_size);
    
    reveal(log_entry_alive_value);
    
    assert(log_entry_alive_value(i, buffer_size) == alive_i);
    assert(log_entry_alive_value(i + (buffer_size as int), buffer_size) == alive_i_plus_size);
    
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
