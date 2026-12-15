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
    
    // Compute the expressions step by step
    let term1 = logical1 / buffer_size as int;
    let term2 = logical2 / buffer_size as int;
    
    // The difference between the two terms is exactly 1
    assert(term2 == term1 + 1);
    
    // Now we analyze the parity of each term
    let parity1 = term1 % 2;
    let parity2 = term2 % 2;
    
    // Since term2 = term1 + 1, the parities differ
    assert(parity1 != parity2);
    
    // Therefore, the result of the function differs
    assert(log_entry_alive_value(logical1, buffer_size) != log_entry_alive_value(logical2, buffer_size));
}


}
