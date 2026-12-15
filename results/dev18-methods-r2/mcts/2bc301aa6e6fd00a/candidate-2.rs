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
    
    let log_i = log(buffer_size as int, i);
    let log_i_plus_buffer = log(buffer_size as int, i + (buffer_size as int));
    
    // Use lemma_log_s to relate log(i) and log(i + buffer_size)
    if i >= buffer_size as int {
        lemma_log_s(buffer_size as int, i);
        lemma_log_s(buffer_size as int, i + (buffer_size as int));
        
        // Since i >= buffer_size, we have i / buffer_size >= 1
        // And thus log(i) = 1 + log(i / buffer_size)
        // Similarly for i + buffer_size
        assert(log_i == 1 + log((buffer_size as int), i / (buffer_size as int)));
        assert(log_i_plus_buffer == 1 + log((buffer_size as int), (i + (buffer_size as int)) / (buffer_size as int)));
        
        // Now consider the parity of (i / buffer_size) vs ((i + buffer_size) / buffer_size)
        // Since (i + buffer_size) / buffer_size = i / buffer_size + 1
        // The parity changes, so the result of modulo 2 also changes
        
        let quotient_i = i / (buffer_size as int);
        let quotient_i_plus_buffer = (i + (buffer_size as int)) / (buffer_size as int);
        
        assert(quotient_i_plus_buffer == quotient_i + 1);
        
        // The two quotients differ by 1, so they have different parity
        assert(quotient_i % 2 != quotient_i_plus_buffer % 2);
        
        // Therefore the result of the modulo operation differs
        assert(((i / buffer_size as int) % 2) != (((i + (buffer_size as int)) / buffer_size as int) % 2));
    } else {
        // If i < buffer_size, then i + buffer_size >= buffer_size
        // But since we're looking at the effect of adding buffer_size,
        // we can still apply similar reasoning.
        assert(i + (buffer_size as int) >= buffer_size as int);
        lemma_log_s(buffer_size as int, i + (buffer_size as int));
        
        // When i < buffer_size, i / buffer_size == 0
        // When i + buffer_size >= buffer_size, (i + buffer_size) / buffer_size >= 1
        // So the parity changes from 0 to 1 (or vice versa)
        assert((i / buffer_size as int) % 2 == 0);
        assert(((i + (buffer_size as int)) / buffer_size as int) % 2 == 1);
    }
}


}
