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
    
    let log_i = log(i / buffer_size as int, buffer_size);
    let log_i_plus = log((i + (buffer_size as int)) / buffer_size as int, buffer_size);
    
    // By the definition of log_entry_alive_value, we have:
    // log_entry_alive_value(i, buffer_size) = ((i / buffer_size) % 2) == 0
    // log_entry_alive_value(i + buffer_size, buffer_size) = (((i + buffer_size) / buffer_size) % 2) == 0
    
    // Since (i + buffer_size) / buffer_size = i / buffer_size + 1, we can reason about the parity.
    
    // We use the fact that (i / buffer_size) and (i / buffer_size + 1) differ by 1.
    // Therefore, their mod 2 values will differ.
    
    // Let's prove that (i / buffer_size) % 2 != (i / buffer_size + 1) % 2
    
    assert((i / buffer_size as int) % 2 != (i / buffer_size as int + 1) % 2);
    
    // Now, since log_entry_alive_value uses this modulo operation,
    // it follows that the two values are different.
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
