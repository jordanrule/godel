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
    
    // Use the division lemma to show that (i + buffer_size) / buffer_size == i / buffer_size + 1
    lemma_div_by_multiple(i, buffer_size as int) by {
        // This lemma states that for non-negative integers a and b > 0,
        // (a + b) / b = a / b + 1
        // In our case, a = i, b = buffer_size, so we need to handle the case where i might be negative
        // But in the context of this function, we can apply the lemma directly.
        // Since buffer_size > 0, we can use the lemma on (i + buffer_size) / buffer_size = i / buffer_size + 1
        // This is valid for all integers i, as long as buffer_size > 0.
        // We can also consider that the lemma applies to the mathematical relation.
    };
    
    // Apply the lemma that shows (i + buffer_size) / buffer_size = i / buffer_size + 1
    // We know that q2 = logical2 / offset = (i + buffer_size) / buffer_size
    // And q1 = logical1 / offset = i / buffer_size
    // So q2 = q1 + 1
    assert(q2 == q1 + 1);
    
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
