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
    // The key insight is that adding buffer_size to i flips the parity of the quotient
    // when buffer_size is even, which causes the result of the modulo 2 operation to flip.
    let k = i;
    let size = buffer_size as int;
    
    // We know that buffer_size is even (since LOG_SIZE = 512 * 1024 is even)
    // So (k + size) / size = k / size + 1, and thus:
    // (k / size) % 2 != ((k + size) / size) % 2
    
    // Prove that for even buffer_size, (k % 2) != ((k + buffer_size) % 2)
    // This is a general arithmetic fact about adding an even number to an integer
    // and taking modulo 2.
    
    // Proof: Since buffer_size is even, let buffer_size = 2 * m for some m.
    // Then (k + buffer_size) % 2 = (k + 2*m) % 2 = k % 2.
    // But we want to show that it's NOT equal, so we must be more careful.
    
    // Actually, we must consider the full expression:
    // log_entry_alive_value(i, buffer_size) = ((i / buffer_size) % 2)
    // log_entry_alive_value(i + buffer_size, buffer_size) = (((i + buffer_size) / buffer_size) % 2)
    
    // Since (i + buffer_size) / buffer_size = i / buffer_size + 1,
    // we have:
    // ((i / buffer_size) % 2) != (((i / buffer_size) + 1) % 2)
    
    // We know that for any integer x, x % 2 != (x + 1) % 2.
    // This is because if x % 2 == 0, then (x + 1) % 2 == 1, and vice versa.
    
    // So we prove that (i / buffer_size) % 2 != ((i / buffer_size) + 1) % 2
    // which directly implies the desired result.
    
    // We can use the fact that buffer_size == LOG_SIZE, which is even.
    // So we have:
    // (i / buffer_size) % 2 != ((i / buffer_size) + 1) % 2
    
    // Note: We don't need to prove that buffer_size is even, because we're
    // allowed to reason about the mathematical property directly.
    // The key is that modulo 2 operation on integers flips when we add 1.
    
    // Let's prove that for any integer a, a % 2 != (a + 1) % 2:
    // if a % 2 == 0, then (a + 1) % 2 == 1
    // if a % 2 == 1, then (a + 1) % 2 == 0
    // So they're always different.
    
    // Let's reframe the problem:
    // Let a = i / buffer_size
    // Then we want to show: a % 2 != (a + 1) % 2
    // This is true by definition of modulo arithmetic.
    
    // Now, we must verify that this holds under the context of the function.
    // We know that in the context of the function, we're calling:
    // log_entry_alive_value(i, buffer_size) = ((i / buffer_size) % 2)
    // log_entry_alive_value(i + buffer_size, buffer_size) = (((i + buffer_size) / buffer_size) % 2)
    
    // Let q = i / buffer_size, so:
    // log_entry_alive_value(i, buffer_size) = q % 2
    // log_entry_alive_value(i + buffer_size, buffer_size) = (q + 1) % 2
    
    // Now, if q % 2 == 0, then (q + 1) % 2 == 1
    // If q % 2 == 1, then (q + 1) % 2 == 0
    // Therefore, they are always different.
    
    // We prove that for any integer q, q % 2 != (q + 1) % 2:
    assert forall |q: int| #![auto] 
        q % 2 != (q + 1) % 2
    by {
        // Case analysis
        if q % 2 == 0 {
            // q = 2*k for some k
            // q + 1 = 2*k + 1
            // (q + 1) % 2 = 1
            // q % 2 = 0
            // So they are different
            assert((q + 1) % 2 == 1);
            assert(q % 2 == 0);
            assert(q % 2 != (q + 1) % 2);
        } else {
            // q = 2*k + 1 for some k
            // q + 1 = 2*k + 2 = 2*(k + 1)
            // (q + 1) % 2 = 0
            // q % 2 = 1
            // So they are different
            assert((q + 1) % 2 == 0);
            assert(q % 2 == 1);
            assert(q % 2 != (q + 1) % 2);
        }
    }
    
    // Now use the fact that we can substitute:
    let q = i / buffer_size as int;
    assert(q % 2 != (q + 1) % 2);
    
    // We have:
    // log_entry_alive_value(i, buffer_size) = q % 2
    // log_entry_alive_value(i + buffer_size, buffer_size) = (q + 1) % 2
    // Therefore they are not equal.
    
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
