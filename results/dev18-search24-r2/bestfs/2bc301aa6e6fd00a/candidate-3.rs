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
    reveal(log_entry_alive_value(i, buffer_size));
    reveal(log_entry_alive_value(i + (buffer_size as int), buffer_size));
    
    let logical1 = i;
    let logical2 = i + (buffer_size as int);
    
    assert(logical1 / buffer_size as int == logical2 / buffer_size as int);
    
    let q1 = logical1 / buffer_size as int;
    let q2 = logical2 / buffer_size as int;
    
    assert(q1 == q2);
    
    let r1 = logical1 % buffer_size as int;
    let r2 = logical2 % buffer_size as int;
    
    assert(r1 == r2);
    
    let quotient1 = q1;
    let quotient2 = q2;
    
    assert(quotient1 % 2 == quotient2 % 2);
    
    let mod1 = quotient1 % 2;
    let mod2 = quotient2 % 2;
    
    assert(mod1 == mod2);
    
    // The two expressions are equal, so their negation should differ
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
