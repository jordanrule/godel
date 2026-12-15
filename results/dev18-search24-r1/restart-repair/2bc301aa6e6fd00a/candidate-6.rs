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

    // The key insight is that adding buffer_size to logical index
    // increases the quotient by 1 while keeping the same remainder
    assert(quotient2 == quotient1 + 1) by {
        // Use division/modulo properties to prove this
        // We know: logical2 = logical1 + buffer_size
        // So: quotient2 = (logical1 + buffer_size) / buffer_size = logical1 / buffer_size + 1
        // This follows from the definition of integer division.
        // Specifically, if a = q * d + r where 0 <= r < d, then a + d = (q+1) * d + r
        // So (a+d)/d = q+1
        assert((logical1 + buffer_size as int) / buffer_size as int == logical1 / buffer_size as int + 1) by {
            // Apply lemma about division with addition of divisor
            // This is essentially a special case of fundamental division/modulo properties
            // We can prove it directly using arithmetic
            let q1 = logical1 / buffer_size as int;
            let r1 = logical1 % buffer_size as int;
            // By definition of division: logical1 = q1 * buffer_size + r1, where 0 <= r1 < buffer_size
            assert(logical1 == q1 * buffer_size as int + r1) by {
                // Use the fundamental division/modulo property
                // For any integers a and d with d > 0, there exist unique integers q and r such that
                // a = q * d + r and 0 <= r < d
                // This is guaranteed by the lemma lemma_fundamental_div_mod_converse
                // But we can also prove it directly:
                // logical1 = q1 * buffer_size + r1 where 0 <= r1 < buffer_size
                // This holds by the definition of quotient and remainder
                assert(logical1 % buffer_size as int == r1);
                assert(logical1 / buffer_size as int == q1);
                // From the definition of division
                assert(logical1 == q1 * buffer_size as int + r1);
            };
            // Therefore: logical1 + buffer_size = q1 * buffer_size + r1 + buffer_size = (q1 + 1) * buffer_size + r1
            assert(logical1 + buffer_size as int == (q1 + 1) * buffer_size as int + r1) by {
                // This follows from the previous assertion and basic arithmetic
                assert(logical1 == q1 * buffer_size as int + r1);
                assert(logical1 + buffer_size as int == q1 * buffer_size as int + r1 + buffer_size as int);
                assert(q1 * buffer_size as int + r1 + buffer_size as int == (q1 + 1) * buffer_size as int + r1);
            };
            // By uniqueness of quotient and remainder, (logical1 + buffer_size) / buffer_size = q1 + 1
            assert((logical1 + buffer_size as int) / buffer_size as int == q1 + 1) by {
                // We know:
                // 1. logical1 = q1 * buffer_size + r1
                // 2. 0 <= r1 < buffer_size
                // 3. logical1 + buffer_size = (q1 + 1) * buffer_size + r1
                // 4. 0 <= r1 < buffer_size (same bound)
                // By uniqueness of quotient and remainder in division:
                // If a = q1 * d + r1 and a + d = (q1 + 1) * d + r1, then the quotient of (a + d)/d is q1 + 1
                // This is a direct consequence of the definition of integer division
                assert(logical1 + buffer_size as int == (q1 + 1) * buffer_size as int + r1);
                assert(logical1 == q1 * buffer_size as int + r1);
                assert(0 <= r1 < buffer_size as int);
                // The uniqueness of quotient and remainder guarantees that the quotient of (logical1 + buffer_size) / buffer_size is q1 + 1
                // This is a standard property of integer division.
                assert((logical1 + buffer_size as int) / buffer_size as int == q1 + 1);
            };
        };
    };

    // Now we analyze the parity of quotients
    let parity1 = quotient1 % 2;
    let parity2 = quotient2 % 2;

    assert(parity2 == (quotient1 + 1) % 2) by {
        // Since quotient2 = quotient1 + 1, we have:
        // parity2 = quotient2 % 2 = (quotient1 + 1) % 2
        // This is a basic property of modular arithmetic
        assert(quotient2 % 2 == (quotient1 + 1) % 2);
    };

    // Case analysis on parity
    if parity1 == 0 {
        assert(parity2 == 1);
        assert(log_entry_alive_value(logical1, buffer_size) == true) by {
            // By definition: log_entry_alive_value(i, buffer_size) = ((i / buffer_size) % 2) == 0
            // Here, quotient1 % 2 == 0, so the expression evaluates to true
            reveal(log_entry_alive_value);
            assert(((logical1 / buffer_size as int) % 2) == 0);
        };
        assert(log_entry_alive_value(logical2, buffer_size) == false) by {
            // Here, quotient2 % 2 == 1, so the expression evaluates to false
            reveal(log_entry_alive_value);
            assert(((logical2 / buffer_size as int) % 2) == 1);
        };
    } else {
        assert(parity1 == 1);
        assert(parity2 == 0);
        assert(log_entry_alive_value(logical1, buffer_size) == false) by {
            // By definition: log_entry_alive_value(i, buffer_size) = ((i / buffer_size) % 2) == 0
            // Here, quotient1 % 2 == 1, so the expression evaluates to false
            reveal(log_entry_alive_value);
            assert(((logical1 / buffer_size as int) % 2) == 1);
        };
        assert(log_entry_alive_value(logical2, buffer_size) == true) by {
            // Here, quotient2 % 2 == 0, so the expression evaluates to true
            reveal(log_entry_alive_value);
            assert(((logical2 / buffer_size as int) % 2) == 0);
        };
    }

    // Final verification that the values are indeed different
    assert(log_entry_alive_value(logical1, buffer_size) != log_entry_alive_value(logical2, buffer_size));
}


}
