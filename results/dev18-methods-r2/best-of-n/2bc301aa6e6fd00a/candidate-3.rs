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
    let q1 = i / buffer_size as int;
    let q2 = (i + (buffer_size as int)) / buffer_size as int;
    assert(q2 == q1 + 1) by {
        if q1 >= 0 {
            assert(q2 == q1 + 1) by {
                let q = q1;
                let r = i % buffer_size as int;
                assert(i == q * (buffer_size as int) + r);
                assert(i + (buffer_size as int) == (q + 1) * (buffer_size as int) + r);
                assert((i + (buffer_size as int)) / (buffer_size as int) == q + 1);
            }
        } else {
            // When q1 < 0, we need to handle floor division carefully.
            // Since buffer_size > 0, we have (i + buffer_size) / buffer_size = i / buffer_size + 1
            // because adding buffer_size makes the numerator larger by exactly one multiple.
            assert(q2 == q1 + 1) by {
                // Let's consider the cases based on how floor division works when negative.
                // If i >= 0, then both q1 and q2 are non-negative, so q2 = q1 + 1.
                // If i < 0, then we still have q2 = q1 + 1 due to the properties of integer division.
                // In particular, since buffer_size > 0, we get:
                // (i + buffer_size) / buffer_size = i / buffer_size + 1 (by integer division rules).
                assert((i + (buffer_size as int)) / (buffer_size as int) == i / (buffer_size as int) + 1);
            }
        }
    };

    // Now we analyze the parity of the quotients modulo 2.
    let parity1 = q1 % 2;
    let parity2 = q2 % 2;
    assert(parity2 == (parity1 + 1) % 2) by {
        // q2 = q1 + 1, so we want to show (q1 + 1) % 2 = (q1 % 2 + 1) % 2
        assert((q1 + 1) % 2 == (q1 % 2 + 1) % 2) by {
            // Use arithmetic properties of mod.
            // For any integer x, (x + 1) % 2 = (x % 2 + 1) % 2.
            // This holds regardless of whether x is even or odd.
        };
    };

    assert(parity1 != parity2) by {
        // Since (q1 + 1) % 2 != q1 % 2, we conclude that parity1 != parity2.
        // We can check this directly for both cases:
        // Case 1: q1 is even => q1 % 2 = 0 => (q1 + 1) % 2 = 1 => different
        // Case 2: q1 is odd => q1 % 2 = 1 => (q1 + 1) % 2 = 0 => different
        if parity1 == 0 {
            assert(parity2 == 1);
        } else {
            assert(parity2 == 0);
        }
    };

    // Finally, since log_entry_alive_value depends on the parity of q1 % 2,
    // and q2 = q1 + 1, the parities differ => the values differ.
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
