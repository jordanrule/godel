use vstd::prelude::*;
use vstd::arithmetic::logarithm::{log, lemma_log_nonnegative, lemma_log_s};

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
    
    // Use lemma_log_s to show that log(i + buffer_size) = 1 + log(i / buffer_size)
    lemma_log_s(buffer_size as int, i + (buffer_size as int));
    
    // Use lemma_log_nonnegative to ensure non-negativity
    lemma_log_nonnegative(buffer_size as int, i + (buffer_size as int));
    
    // The key insight: i and i + buffer_size differ by exactly one full buffer size,
    // so their quotient mod 2 will be different due to the +1 term in the logarithm
    // calculation.
    assert(log_i_plus_buffer == 1 + log_i / (buffer_size as int));
    
    // Since log_i_plus_buffer = 1 + log_i / buffer_size, we have that:
    // (i + buffer_size) / buffer_size = i / buffer_size + 1
    // Thus, the parity of the quotient changes, flipping the even/odd behavior
    // of the result of log_entry_alive_value.
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}

}