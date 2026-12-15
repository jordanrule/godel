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
        // This is true because division truncates toward zero, so adding buffer_size
        // increases the quotient by 1.
        assert(quotient2 * (buffer_size as int) <= logical2);
        assert(logical2 <= (quotient2 + 1) * (buffer_size as int));
        assert(quotient1 * (buffer_size as int) <= logical1);
        assert(logical1 <= (quotient1 + 1) * (buffer_size as int));

        // Because logical2 = logical1 + buffer_size:
        // quotient1 * buffer_size <= logical1 < (quotient1 + 1) * buffer_size
        // (quotient1 * buffer_size) + buffer_size <= logical1 + buffer_size < (quotient1 + 1) * buffer_size + buffer_size
        // So:
        // (quotient1 + 1) * buffer_size <= logical2 < (quotient1 + 2) * buffer_size
        // Thus quotient2 = quotient1 + 1.

        // The following assertions can be proven using arithmetic properties
        // and the fact that buffer_size > 0.
        assert(logical2 == logical1 + (buffer_size as int));
        assert(quotient2 == quotient1 + 1);
    };

    assert(remainder1 == remainder2) by {
        // We know quotient2 = quotient1 + 1
        // Then quotient1 % 2 and (quotient1 + 1) % 2 are different:
        // if quotient1 is even, then quotient1 % 2 = 0 and (quotient1 + 1) % 2 = 1
        // if quotient1 is odd, then quotient1 % 2 = 1 and (quotient1 + 1) % 2 = 0
        // Therefore, remainder1 and remainder2 are different.

        // Case analysis: quotient1 % 2 == 0 or quotient1 % 2 == 1
        assert(remainder1 == quotient1 % 2);
        assert(remainder2 == quotient2 % 2);
        assert(quotient2 == quotient1 + 1);

        // Prove that remainder1 != remainder2
        assert(remainder1 != remainder2) by {
            // Let's consider two cases
            let q = quotient1;
            if q % 2 == 0 {
                // q is even, so q % 2 = 0, and (q + 1) % 2 = 1
                assert(q % 2 == 0);
                assert((q + 1) % 2 == 1);
                assert(remainder1 == 0);
                assert(remainder2 == 1);
                assert(remainder1 != remainder2);
            } else {
                // q is odd, so q % 2 = 1, and (q + 1) % 2 = 0
                assert(q % 2 == 1);
                assert((q + 1) % 2 == 0);
                assert(remainder1 == 1);
                assert(remainder2 == 0);
                assert(remainder1 != remainder2);
            }
        };
    };

    // Now we show that log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + buffer_size, buffer_size)
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
