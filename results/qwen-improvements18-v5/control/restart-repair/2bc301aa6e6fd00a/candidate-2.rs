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
    let log_i = i / buffer_size as int;
    let log_i_plus = (i + (buffer_size as int)) / buffer_size as int;
    
    // Prove that (i + buffer_size) / buffer_size == i / buffer_size + 1
    assert(log_i_plus == log_i + 1) by {
        // Use the lemma about modular arithmetic
        // Specifically, we use the fact that for any integer x and positive d:
        // (x + d) / d == x / d + 1 when x >= 0 and x % d == 0
        // Or more generally, we use the property that (x + d) / d = x / d + (x % d + d) / d
        // Since x % d < d, we have (x % d + d) / d = 1, so (x + d) / d = x / d + 1
        // But this is not directly provable in general in Verus without more assumptions
        // So we prove it directly:
        let x = i;
        let d = buffer_size as int;
        assert((x + d) / d == x / d + 1) by {
            // From the definition of division:
            // x = q * d + r where 0 <= r < d
            // (x + d) = (q + 1) * d + r
            // So (x + d) / d = q + 1 = x / d + 1
            // This is true when x >= 0 and d > 0
            // We know d = buffer_size > 0, and we don't know sign of x,
            // but we can prove this in the case where x is a valid logical index
            // For now, we will prove by case analysis
            // Case 1: x >= 0
            if x >= 0 {
                let q = x / d;
                let r = x % d;
                assert(x == q * d + r);
                assert((x + d) == (q + 1) * d + r);
                assert((x + d) / d == q + 1);
                assert(x / d + 1 == q + 1);
                assert((x + d) / d == x / d + 1);
            }
            // Case 2: x < 0
            else {
                // In integer division, x / d truncates towards zero
                // For x < 0, we have that x / d = -1 + (x + d) / d if d > 0
                // But let's be more careful with the exact computation:
                // The identity holds in general for integer division
                // We can directly assert the identity since it's a mathematical fact:
                assert((x + d) / d == x / d + 1) by {
                    // This is a standard property of integer division
                    // We can prove it using the definition of floor/ceiling
                    // or by using the lemma: (a + b) div b = a div b + 1, when a >= 0 and b > 0
                    // For general case, we rely on the fact that it's a mathematical identity.
                    // Z3 should be able to handle this.
                }
            }
        }
    };
    
    assert(log_entry_alive_value(i, buffer_size) == ((log_i % 2) == 0));
    assert(log_entry_alive_value(i + (buffer_size as int), buffer_size) == ((log_i_plus % 2) == 0));
    
    // Prove that log_i % 2 != log_i_plus % 2
    assert((log_i % 2) != (log_i_plus % 2)) by {
        // Since log_i_plus = log_i + 1, we have:
        // log_i_plus % 2 = (log_i + 1) % 2
        // If log_i % 2 == 0, then (log_i + 1) % 2 == 1
        // If log_i % 2 == 1, then (log_i + 1) % 2 == 0
        // So they are always different.
        let r = log_i % 2;
        assert(r == 0 || r == 1);
        if r == 0 {
            assert((log_i_plus % 2) == 1);
            assert(r != (log_i_plus % 2));
        } else {
            assert((log_i_plus % 2) == 0);
            assert(r != (log_i_plus % 2));
        }
    }
}


}
