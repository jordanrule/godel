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
    let offset = buffer_size as int;
    let logical1 = i;
    let logical2 = i + offset;
    
    // Compute the first part of the condition
    let quotient1 = logical1 / buffer_size as int;
    let remainder1 = quotient1 % 2;
    
    // Compute the second part of the condition
    let quotient2 = logical2 / buffer_size as int;
    let remainder2 = quotient2 % 2;
    
    // The key insight is that (logical1 + buffer_size) / buffer_size = logical1 / buffer_size + 1
    // So we can show that the parity changes when we add buffer_size
    
    assert(quotient2 == quotient1 + 1) by {
        // Since logical2 = logical1 + buffer_size, and both are integers:
        // quotient2 = (logical1 + buffer_size) / buffer_size = logical1 / buffer_size + buffer_size / buffer_size = quotient1 + 1
        // This holds because buffer_size is positive and integer division truncates towards zero
    };
    
    // Now we analyze the effect of adding 1 to the quotient on the modulo 2 result:
    // If quotient1 % 2 == 0, then (quotient1 + 1) % 2 == 1
    // If quotient1 % 2 == 1, then (quotient1 + 1) % 2 == 0
    
    assert(remainder1 != remainder2) by {
        // Directly from the above reasoning:
        // remainder1 = quotient1 % 2
        // remainder2 = (quotient1 + 1) % 2
        // These differ by exactly 1 mod 2, so they're different.
        assert(quotient1 % 2 != (quotient1 + 1) % 2) by {
            // For any integer x, x % 2 != (x + 1) % 2
            // This is trivial since consecutive integers have opposite parity
        };
    };
    
    // Finally, since the two remainders are different, the boolean values are different:
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
