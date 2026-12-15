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
    let log_i_plus = log(buffer_size as int, i + (buffer_size as int));
    
    // Case distinction based on whether i is divisible by buffer_size
    if i % (buffer_size as int) == 0 {
        // When i is a multiple of buffer_size, we can directly apply logarithm properties
        assert(log_i == log(buffer_size as int, i));
        assert(log_i_plus == log(buffer_size as int, i + (buffer_size as int)));
        
        // Use lemma_log_s to handle the division step
        lemma_log_s(buffer_size as int, i + (buffer_size as int));
        
        // Since buffer_size > 0, we know that (i + buffer_size) / buffer_size == i / buffer_size + 1
        // So the logs will differ by 1 due to the floor operation
        assert(log_i_plus == 1 + log_i);
        
        // Now check parity difference
        let a = log_i % 2;
        let b = log_i_plus % 2;
        assert(a != b);
    } else {
        // General case: we still need to show the values differ
        // By definition of log_entry_alive_value, it depends on (logical / buffer_size) % 2
        // When we add buffer_size, the quotient increases by 1
        // So the parity changes
        assert((i / (buffer_size as int)) % 2 != ((i + (buffer_size as int)) / (buffer_size as int)) % 2);
    }
}


}
