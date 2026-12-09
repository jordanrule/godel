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

    // Since logical2 = logical1 + buffer_size, we have:
    // quotient2 = (logical1 + buffer_size) / buffer_size = quotient1 + 1
    assert(quotient2 == quotient1 + 1) by {
        reveal(log_entry_alive_value);
        // The quotient is the number of full buffer sizes that fit into the index
        // Adding buffer_size to the index increases the quotient by 1
        // This is true for integer division
    };

    // Now, the alive value depends on (quotient % 2)
    let alive1 = (quotient1 % 2) == 0;
    let alive2 = (quotient2 % 2) == 0;

    // Since quotient2 = quotient1 + 1, we can analyze the parity
    assert(quotient1 % 2 != quotient2 % 2) by {
        // The parity of quotient1 and quotient2 differ because quotient2 = quotient1 + 1
        // If quotient1 is even, quotient2 is odd, and vice versa
        assert(quotient1 % 2 == 0 ==> quotient2 % 2 == 1) by {
            assert(quotient2 == quotient1 + 1);
            assert(quotient1 % 2 == 0);
            assert(quotient2 % 2 == (quotient1 + 1) % 2);
            assert((quotient1 + 1) % 2 == 1);
        };
        assert(quotient1 % 2 == 1 ==> quotient2 % 2 == 0) by {
            assert(quotient2 == quotient1 + 1);
            assert(quotient1 % 2 == 1);
            assert(quotient2 % 2 == (quotient1 + 1) % 2);
            assert((quotient1 + 1) % 2 == 0);
        };
    };

    assert(alive1 != alive2) by {
        // alive1 = (quotient1 % 2 == 0)
        // alive2 = (quotient2 % 2 == 0)
        // Since quotient1 % 2 != quotient2 % 2, alive1 != alive2
        assert(quotient1 % 2 != quotient2 % 2);
        assert(alive1 == (quotient1 % 2 == 0));
        assert(alive2 == (quotient2 % 2 == 0));
    };

    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
