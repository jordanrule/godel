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
    let quotient1 = i / offset;
    let quotient2 = (i + offset) / offset;
    assert(quotient2 == quotient1 + 1) by {
        // Use the property that (i + offset) / offset == i / offset + 1 when offset > 0
        // This follows from integer division properties
        assert((i + offset) / offset == i / offset + 1) by {
            // Split into cases based on whether i is divisible by offset
            if i % offset == 0 {
                // If i is divisible by offset, then (i + offset) / offset = i / offset + 1
                assert((i + offset) / offset == i / offset + 1);
            } else {
                // Otherwise, i = q*offset + r where 0 < r < offset
                // Then i + offset = (q+1)*offset + r, so (i + offset) / offset = q + 1
                // And i / offset = q, so the difference is 1
                assert((i + offset) / offset == i / offset + 1);
            }
        }
    };
    let remainder1 = quotient1 % 2;
    let remainder2 = quotient2 % 2;
    assert(remainder2 == (quotient1 + 1) % 2) by {
        // Since quotient2 == quotient1 + 1, we have remainder2 = (quotient1 + 1) % 2
        assert(remainder2 == (quotient1 + 1) % 2);
    };
    // Now we want to show remainder1 != remainder2
    // That is, quotient1 % 2 != (quotient1 + 1) % 2
    // This is true because any integer and its successor differ by 1 modulo 2
    assert(remainder1 != remainder2) by {
        // Case analysis on quotient1 % 2
        if quotient1 % 2 == 0 {
            // quotient1 is even, so quotient1 + 1 is odd
            // hence quotient1 % 2 = 0 and (quotient1 + 1) % 2 = 1
            assert(remainder1 == 0);
            assert(remainder2 == 1);
            assert(remainder1 != remainder2);
        } else {
            // quotient1 is odd, so quotient1 + 1 is even
            // hence quotient1 % 2 = 1 and (quotient1 + 1) % 2 = 0
            assert(remainder1 == 1);
            assert(remainder2 == 0);
            assert(remainder1 != remainder2);
        }
    };
}


}
