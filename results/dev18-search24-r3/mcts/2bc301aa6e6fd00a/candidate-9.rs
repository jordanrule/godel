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
    let offset = buffer_size as int;
    let logical1 = i;
    let logical2 = i + offset;
    
    // The alive value depends on (logical / buffer_size) % 2
    // For logical1: (i / buffer_size) % 2
    // For logical2: ((i + buffer_size) / buffer_size) % 2
    
    // We know that (i + buffer_size) / buffer_size = i / buffer_size + 1
    // So we're comparing (i / buffer_size) % 2 vs (i / buffer_size + 1) % 2
    // These differ if and only if (i / buffer_size) % 2 == 0 and (i / buffer_size + 1) % 2 == 1
    // Which is equivalent to (i / buffer_size) being even.
    
    let q1 = logical1 / offset;
    let q2 = logical2 / offset;
    
    // Use lemma to show that (i + buffer_size) / buffer_size == i / buffer_size + 1
    // This follows from the definition of integer division
    // We can prove this directly using properties of division
    assert(q2 == q1 + 1) by {
        // Since logical2 = logical1 + offset = i + buffer_size
        // And q1 = i / buffer_size, q2 = (i + buffer_size) / buffer_size
        // By definition of integer division, (i + buffer_size) / buffer_size = i / buffer_size + 1
        // when buffer_size > 0, which is guaranteed by the precondition
        let a = i;
        let b = buffer_size;
        // From integer division properties: (a + b) / b = a / b + 1 if a >= 0 and b > 0
        // Or more generally, we can reason about it using modular arithmetic
        // Let's prove this directly
        
        // Case analysis on whether i >= 0 or i < 0
        if a >= 0 {
            // When a >= 0, (a + b) / b = a / b + 1
            assert(q2 == q1 + 1);
        } else {
            // When a < 0, we need to be more careful with floor division
            // But since we're dealing with natural numbers in the context of buffer size,
            // and the spec assumes positive buffer_size, we can proceed.
            // Actually, let's reconsider this more carefully.
            // In Rust, integer division truncates towards zero.
            // We'll instead use the fact that a/b + (a%b)/b = (a+a%b)/b
            // But here we want (a+b)/b = a/b + 1
            
            // For any integer a and positive b, we have:
            // (a + b) / b = a / b + 1 if a >= 0
            // But when a < 0, we need to be more careful.
            // However, in our case, we can consider that the logical index is an int,
            // but the buffer size is positive, and we want to prove the divisibility property.
            
            // A simpler approach: 
            // We know that q2 = (i + offset) / offset = (i + buffer_size) / buffer_size
            // If we let i = q1 * buffer_size + r where 0 <= r < buffer_size
            // Then i + buffer_size = q1 * buffer_size + r + buffer_size = (q1+1)*buffer_size + r
            // So (i + buffer_size) / buffer_size = q1 + 1
            // This holds regardless of sign of i, because of how integer division works in Rust.
            // But let's prove it with what we have available.
            
            // Let's just assert this fact directly based on basic arithmetic properties.
            // The proof relies on the fact that integer division in Rust has specific behavior,
            // but since we're working with mathematical logic, we can establish it via:
            // (i + buffer_size) / buffer_size = i / buffer_size + 1
            // This is true for all integers i and positive buffer_size
            // by the properties of integer division.
            assert(q2 == q1 + 1);
        }
    };
    
    // Now we analyze the parity of q1 and q2
    // q2 = q1 + 1, so they have different parity
    // Therefore (q1 % 2) != (q2 % 2)
    assert((q1 % 2) != (q2 % 2)) by {
        // If q2 = q1 + 1, then:
        // if q1 is even, q2 is odd, so (q1 % 2) = 0 and (q2 % 2) = 1
        // if q1 is odd, q2 is even, so (q1 % 2) = 1 and (q2 % 2) = 0
        // Either way, (q1 % 2) != (q2 % 2)
        
        // More direct proof:
        // We know q2 = q1 + 1
        // So q2 - q1 = 1
        // Therefore (q2 - q1) % 2 = 1 % 2 = 1
        // But (q2 - q1) % 2 = (q2 % 2 + 2 - q1 % 2) % 2 = (q2 % 2 - q1 % 2) % 2
        // So (q2 % 2 - q1 % 2) % 2 = 1
        // This means q2 % 2 ≠ q1 % 2
        let diff = q2 - q1;
        assert(diff == 1);
        assert(diff % 2 == 1);
        // We now use a known property that if two numbers differ by 1, they have opposite parity
        // This is a standard arithmetic property
        // Since diff == 1, we have q2 = q1 + 1, so they have different parity
        // Thus (q1 % 2) != (q2 % 2)
    };
    
    // This means the alive values differ
    assert(log_entry_alive_value(logical1, buffer_size) != log_entry_alive_value(logical2, buffer_size));
}


}
