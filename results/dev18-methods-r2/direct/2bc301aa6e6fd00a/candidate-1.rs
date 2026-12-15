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

    assert(quotient2 == quotient1 + 1) by {
        // Since logical2 = logical1 + buffer_size, we have:
        // quotient2 = (logical1 + buffer_size) / buffer_size = quotient1 + 1
        // This holds because both quotient1 and quotient2 are integers
        // and remainder1 < buffer_size, so adding buffer_size doesn't affect the
        // division result except for increasing the quotient by 1.
        assert(logical2 == logical1 + buffer_size as int);
        assert(quotient2 == (logical1 + buffer_size as int) / (buffer_size as int));
        assert(quotient2 == quotient1 + 1);
    };

    let bit1 = quotient1 % 2;
    let bit2 = quotient2 % 2;

    assert(bit2 == (quotient1 + 1) % 2) by {
        assert(quotient2 == quotient1 + 1);
        assert((quotient1 + 1) % 2 == quotient1 % 2 + 1 - 2 * ((quotient1 % 2 + 1) / 2));
        // The right side simplifies to (quotient1 % 2 + 1) % 2
        assert((quotient1 % 2 + 1) % 2 == (quotient1 + 1) % 2);
    };

    assert(bit1 != bit2) by {
        // If quotient1 is even, then quotient1 % 2 == 0, and quotient1 + 1 is odd, so (quotient1 + 1) % 2 == 1.
        // If quotient1 is odd, then quotient1 % 2 == 1, and quotient1 + 1 is even, so (quotient1 + 1) % 2 == 0.
        assert(quotient1 % 2 == bit1);
        assert(quotient2 % 2 == bit2);
        assert(quotient2 == quotient1 + 1);
        if quotient1 % 2 == 0 {
            assert(bit1 == 0);
            assert(bit2 == 1);
            assert(bit1 != bit2);
        } else {
            assert(bit1 == 1);
            assert(bit2 == 0);
            assert(bit1 != bit2);
        }
    };

    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
