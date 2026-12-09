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
        // Since buffer_size > 0, we can compute the quotient correctly
        // and the relationship between quotient1 and quotient2 holds.
    };

    // The parity of quotient1 and quotient2 differs because quotient2 = quotient1 + 1
    assert(quotient1 % 2 != quotient2 % 2) by {
        // quotient2 = quotient1 + 1, so their remainders when divided by 2 are different
        assert(quotient1 % 2 == 0 ==> quotient2 % 2 == 1);
        assert(quotient1 % 2 == 1 ==> quotient2 % 2 == 0);
    };

    // Now compute the alive values using the definition
    let alive1 = ((quotient1 % 2) == 0);
    let alive2 = ((quotient2 % 2) == 0);

    // Since quotient1 % 2 != quotient2 % 2, we have alive1 != alive2
    assert(alive1 != alive2) by {
        assert(quotient1 % 2 != quotient2 % 2);
        assert(alive1 == (quotient1 % 2 == 0));
        assert(alive2 == (quotient2 % 2 == 0));
    };

    assert(log_entry_alive_value(logical1, buffer_size) != log_entry_alive_value(logical2, buffer_size));
}


}
