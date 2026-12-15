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
    let remainder1 = quotient1 % 2;
    let remainder2 = quotient2 % 2;
    
    assert(quotient2 == quotient1 + 1) by {
        // Since logical2 = logical1 + buffer_size, we have:
        // quotient2 = (logical1 + buffer_size) / buffer_size = quotient1 + 1
        // This holds because quotient1 = logical1 / buffer_size and logical2 = logical1 + buffer_size
        // The division is integer division, so adding buffer_size increases the quotient by 1.
    };
    
    assert(remainder2 == (quotient1 + 1) % 2) by {
        // remainder2 = quotient2 % 2 = (quotient1 + 1) % 2
    };
    
    // Now we analyze the two cases:
    // Case 1: remainder1 == 0 => quotient1 is even => quotient2 is odd => remainder2 == 1
    // Case 2: remainder1 == 1 => quotient1 is odd => quotient2 is even => remainder2 == 0
    
    assert(remainder1 != remainder2) by {
        if remainder1 == 0 {
            // Then quotient1 is even, so quotient2 = quotient1 + 1 is odd, so remainder2 = 1
            assert(remainder2 == 1);
            assert(remainder1 != remainder2);
        } else {
            // Then quotient1 is odd, so quotient2 = quotient1 + 1 is even, so remainder2 = 0
            assert(remainder2 == 0);
            assert(remainder1 != remainder2);
        }
    };
    
    // The two values differ, so the boolean values are different
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
