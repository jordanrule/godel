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
        // We need to prove that (logical1 + buffer_size) / buffer_size == logical1 / buffer_size + 1
        // This follows from the definition of integer division and the fact that buffer_size > 0
        // We can use the lemma about division and addition
        vstd::arithmetic::div_mod::lemma_mod_adds(logical1, buffer_size as int, buffer_size as int);
        // From the lemma, we know that (logical1 + buffer_size) % buffer_size == logical1 % buffer_size
        // Also, (logical1 + buffer_size) / buffer_size = logical1 / buffer_size + 1
        // This is a standard property of integer division when adding a multiple of the divisor
        // Let's prove it directly using arithmetic properties:
        let q1 = logical1 / buffer_size as int;
        let r1 = logical1 % buffer_size as int;
        let q2 = (logical1 + buffer_size as int) / buffer_size as int;
        let r2 = (logical1 + buffer_size as int) % buffer_size as int;

        assert((q1 * (buffer_size as int) + r1) == logical1);
        assert((q2 * (buffer_size as int) + r2) == logical1 + buffer_size as int);

        assert(r2 == r1) by {
            vstd::arithmetic::div_mod::lemma_mod_adds(logical1, buffer_size as int, buffer_size as int);
        }

        assert(q2 * (buffer_size as int) + r1 == q1 * (buffer_size as int) + r1 + buffer_size as int);
        assert(q2 * (buffer_size as int) == q1 * (buffer_size as int) + buffer_size as int);
        assert(q2 == q1 + 1);
    };

    // The parity of (quotient1 % 2) and ((quotient1 + 1) % 2) are different.
    assert((quotient1 % 2) != ((quotient1 + 1) % 2)) by {
        // The parity of any two consecutive integers is different.
        // If quotient1 is even, quotient1 % 2 == 0, so (quotient1 + 1) % 2 == 1
        // If quotient1 is odd, quotient1 % 2 == 1, so (quotient1 + 1) % 2 == 0
        // In both cases, they are unequal.
        assert(quotient1 % 2 == 0 || quotient1 % 2 == 1);
        if quotient1 % 2 == 0 {
            assert((quotient1 + 1) % 2 == 1);
        } else {
            assert((quotient1 + 1) % 2 == 0);
        }
    };

    // Therefore, the result of log_entry_alive_value is different.
    assert(log_entry_alive_value(logical1, buffer_size) != log_entry_alive_value(logical2, buffer_size));
}


}
