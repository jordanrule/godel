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
    
    let half_size = buffer_size as int / 2;
    let i_quotient = i / buffer_size as int;
    let i_plus_size_quotient = (i + buffer_size as int) / buffer_size as int;
    
    // The key insight is that adding buffer_size shifts the quotient by 1
    // This changes the parity of the quotient, which flips the result of the modulo operation
    assert(i_plus_size_quotient == i_quotient + 1);
    
    let parity_i = i_quotient % 2;
    let parity_i_plus_size = i_plus_size_quotient % 2;
    
    assert(parity_i_plus_size == (i_quotient + 1) % 2);
    assert(parity_i_plus_size == 1 - parity_i);
    
    assert(log_entry_alive_value(i, buffer_size) == (parity_i == 0));
    assert(log_entry_alive_value(i + (buffer_size as int), buffer_size) == (parity_i_plus_size == 0));
    
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
