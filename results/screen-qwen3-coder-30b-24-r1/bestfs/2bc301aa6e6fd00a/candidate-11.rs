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
    let quotient1 = logical1 / buffer_size as int;
    let quotient2 = logical2 / buffer_size as int;
    let remainder1 = logical1 % buffer_size as int;
    let remainder2 = logical2 % buffer_size as int;

    // Use lemma_mod_adds to show that (logical1 + buffer_size) % buffer_size == logical1 % buffer_size
    lemma_mod_adds(logical1, buffer_size as int, buffer_size as int);
    assert(remainder2 == remainder1) by {
        // Apply lemma_mod_adds with appropriate triggers
        lemma_mod_adds(logical1, buffer_size as int, buffer_size as int);
        // The lemma states: (logical1 + buffer_size) % buffer_size == logical1 % buffer_size
        // This directly gives us remainder2 == remainder1
    }

    // From the definition of division, we know:
    // logical2 = quotient2 * buffer_size + remainder2
    // logical1 = quotient1 * buffer_size + remainder1
    // So: (quotient1 * buffer_size + remainder1) + buffer_size = quotient2 * buffer_size + remainder2
    // Simplifying: quotient1 * buffer_size + remainder1 + buffer_size = quotient2 * buffer_size + remainder2
    // Which gives us: quotient2 * buffer_size = quotient1 * buffer_size + buffer_size + remainder1 - remainder2
    // Since remainder1 == remainder2, we get:
    // quotient2 * buffer_size = quotient1 * buffer_size + buffer_size
    // Therefore: quotient2 = quotient1 + 1
    assert(quotient2 == quotient1 + 1);

    // The parity of quotient1 and quotient2 differ:
    assert((quotient1 % 2) != (quotient2 % 2));

    // Therefore, the result of log_entry_alive_value differs:
    assert(log_entry_alive_value(logical1, buffer_size) != log_entry_alive_value(logical2, buffer_size));
}


}
