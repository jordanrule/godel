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

    // Since logical2 = logical1 + buffer_size, we have:
    // quotient2 = (logical1 + buffer_size) / buffer_size = quotient1 + 1
    assert(quotient2 == quotient1 + 1) by {
        // Direct arithmetic reasoning
        assert((logical1 + buffer_size as int) / buffer_size as int == quotient1 + 1);
    };

    // Now, since quotient2 = quotient1 + 1, we have:
    // remainder2 = (quotient1 + 1) % 2 = (remainder1 + 1) % 2
    assert(remainder2 == (remainder1 + 1) % 2) by {
        // Modular arithmetic
        assert((quotient1 + 1) % 2 == (remainder1 + 1) % 2);
    };

    // If remainder1 is 0, then remainder2 is 1, and vice versa.
    assert(remainder1 != remainder2) by {
        // Case analysis:
        if remainder1 == 0 {
            assert(remainder2 == (0 + 1) % 2);
            assert(remainder2 == 1);
        } else {
            assert(remainder1 == 1);
            assert(remainder2 == (1 + 1) % 2);
            assert(remainder2 == 0);
        }
    };

    assert(log_entry_alive_value(logical1, buffer_size) == (remainder1 == 0));
    assert(log_entry_alive_value(logical2, buffer_size) == (remainder2 == 0));

    assert(log_entry_alive_value(logical1, buffer_size) != log_entry_alive_value(logical2, buffer_size));
}


}
