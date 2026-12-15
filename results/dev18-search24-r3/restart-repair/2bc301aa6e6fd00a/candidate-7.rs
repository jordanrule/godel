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
    let offset = buffer_size as int;
    let i_div = i / buffer_size as int;
    let i_plus_offset_div = (i + offset) / buffer_size as int;
    
    // The key insight is that adding buffer_size to i increments the quotient
    // when dividing by buffer_size, which flips the parity of the quotient.
    assert(i_plus_offset_div == i_div + 1);
    
    // Now we analyze the parity of the quotients mod 2
    let parity_i = i_div % 2;
    let parity_i_plus_offset = i_plus_offset_div % 2;
    
    // Since i_plus_offset_div = i_div + 1, their parities are different
    assert(parity_i != parity_i_plus_offset);
    
    // By definition, log_entry_alive_value depends on the parity of (logical / buffer_size)
    assert(log_entry_alive_value(i, buffer_size) == (parity_i == 0));
    assert(log_entry_alive_value(i + offset, buffer_size) == (parity_i_plus_offset == 0));
    
    // Since the parities differ, the boolean values differ
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + offset, buffer_size));
}


}
