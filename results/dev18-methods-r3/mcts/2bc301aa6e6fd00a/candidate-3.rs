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
    
    let log_i = log(buffer_size, i);
    let log_i_plus_buffer = log(buffer_size, i + (buffer_size as int));
    
    // Use the logarithm lemma to relate the two expressions
    lemma_log_s(buffer_size, i + (buffer_size as int));
    
    // The key insight is that adding buffer_size to i changes the quotient
    // when dividing by buffer_size, which flips the parity of the result
    assert(log_i == log_i_plus_buffer || log_i + 1 == log_i_plus_buffer);
    
    // Since we're looking at a difference of quotients mod 2, we can reason
    // that the expression evaluates to different values
    if log_i == log_i_plus_buffer {
        // This case is impossible because buffer_size > 0 and i is an integer
        // So i + buffer_size > i, and thus log(i+buffer_size) >= log(i)+1
        assert(false);
    }
    
    // Now we know log_i + 1 == log_i_plus_buffer
    // So (i / buffer_size) and ((i + buffer_size) / buffer_size) differ by 1
    // Which means they have different parity, hence the modulo 2 will flip
    
    // Specifically, since we are checking ((logical / buffer_size as int) % 2) == 0
    // We get:
    // For i: (i / buffer_size) % 2
    // For i + buffer_size: ((i + buffer_size) / buffer_size) % 2 = (i / buffer_size + 1) % 2
    // These clearly differ in parity, so the boolean values differ
    
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
