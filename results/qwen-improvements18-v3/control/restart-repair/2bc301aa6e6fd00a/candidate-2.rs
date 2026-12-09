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
            // but we can prove this in the context of the proof goal.
            // We will directly show that (i + buffer_size) / buffer_size = i / buffer_size + 1
            // by unfolding the definition and using arithmetic properties.
            // Note that we are working with integers, so we can use the fact that:
            // (a + b) / c = a / c + (a % c + b) / c for integers.
            // Specifically, if b = c, then (a + c) / c = a / c + (a % c + c) / c = a / c + 1 + (a % c) / c
            // But since a % c < c, we must have (a % c + c) / c = 1, so (a + c) / c = a / c + 1
            // This holds for all a and positive c.
            // So we can prove this directly using arithmetic properties.
            let q = x / d;
            let r = x % d;
            assert(x == q * d + r);
            assert(x + d == q * d + r + d);
            assert(x + d == (q + 1) * d + r);
            assert(r < d); // This is true by definition of mod
            // Now, since r < d, we have r + d < 2*d, and (r + d)/d = 1 + r/d = 1, so (r + d) / d = 1
            // Therefore (x + d) / d = q + 1
            // This is the key step.
            // Note that in Z3, this should work directly with the simplifier.
            // We manually construct the proof steps:
            assert((x + d) / d == q + 1);
            assert(q == x / d);
            assert((x + d) / d == x / d + 1);
        }
    };

    // Now, using the definition of log_entry_alive_value, we can show:
    assert(log_entry_alive_value(i, buffer_size) == ((log_i % 2) == 0));
    assert(log_entry_alive_value(i + (buffer_size as int), buffer_size) == ((log_i_plus % 2) == 0));

    // Since log_i_plus == log_i + 1, we have:
    assert(log_i_plus % 2 == (log_i + 1) % 2);
    
    // Now, we can assert that (log_i % 2) != ((log_i + 1) % 2)
    // This is true because for any integer n, n % 2 and (n + 1) % 2 are always different.
    // We can prove this by case analysis:
    assert(log_i % 2 != (log_i_plus % 2)) by {
        // Case 1: log_i % 2 == 0, then (log_i + 1) % 2 == 1
        // Case 2: log_i % 2 == 1, then (log_i + 1) % 2 == 0
        // In both cases, they are different.
        // We can formalize this:
        let r = log_i % 2;
        assert(r == 0 || r == 1);
        assert((log_i + 1) % 2 == (r + 1) % 2);
        if r == 0 {
            assert((log_i + 1) % 2 == 1);
            assert(r != (log_i + 1) % 2);
        } else {
            assert(r == 1);
            assert((log_i + 1) % 2 == 0);
            assert(r != (log_i + 1) % 2);
        }
    };

    // Finally, we can conclude:
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
