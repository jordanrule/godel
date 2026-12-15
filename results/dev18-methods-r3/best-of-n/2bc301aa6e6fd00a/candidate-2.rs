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
    
    let log_i = log(buffer_size as int, i);
    let log_i_plus_buffer = log(buffer_size as int, i + (buffer_size as int));
    
    // Use lemma_log_s to relate the logarithms
    if i >= buffer_size as int {
        lemma_log_s(buffer_size as int, i);
        lemma_log_s(buffer_size as int, i + (buffer_size as int));
        
        // Since i >= buffer_size, we have i / buffer_size >= 1
        // So log(i) = 1 + log(i / buffer_size)
        // And log(i + buffer_size) = 1 + log((i + buffer_size) / buffer_size)
        // But (i + buffer_size) / buffer_size = i / buffer_size + 1
        // So log(i + buffer_size) = 1 + log(i / buffer_size + 1)
        
        // The key insight: we want to show that the parity of (i / buffer_size) 
        // and (i + buffer_size) / buffer_size differs.
        // This is equivalent to showing that the parity of (i / buffer_size) 
        // and (i / buffer_size + 1) differs, which is always true.
        
        // Let's handle the case where i is a multiple of buffer_size
        if i % buffer_size as int == 0 {
            assert(log_i == log(buffer_size as int, i));
            assert(log_i_plus_buffer == log(buffer_size as int, i + buffer_size as int));
            
            // Now we can show that the two values differ in parity
            // log(i) = log(i / buffer_size) + 1 (since i is divisible by buffer_size)
            // log(i + buffer_size) = log(i / buffer_size + 1) + 1
            
            let q = i / buffer_size as int;
            let q_plus_one = q + 1;
            assert(q % 2 != q_plus_one % 2);
            
            // Now we show that log_entry_alive_value changes parity
            assert((q % 2) != (q_plus_one % 2));
        } else {
            // For general case, we know that (i + buffer_size) / buffer_size = i / buffer_size + 1
            let q = i / buffer_size as int;
            let q_plus_one = q + 1;
            assert(q % 2 != q_plus_one % 2);
            
            // So the parities of the quotients differ
            // Which means the alive flags differ
        }
    } else {
        // If i < buffer_size, then both i and i + buffer_size are less than 2 * buffer_size
        // So they will have the same quotient when divided by buffer_size
        // But they will still differ in parity because one is i and the other is i + buffer_size
        
        // This case is simpler since log(i) and log(i + buffer_size) are both 0
        // because i and i + buffer_size are both < buffer_size, so we get 0 from log base buffer_size
        // However, this is not correct. Let's restructure.
        
        // Actually, let's directly reason about the modulo operation
        let q1 = i / buffer_size as int;
        let q2 = (i + buffer_size as int) / buffer_size as int;
        
        assert(q1 == q2 - 1);
        assert((q1 % 2) != (q2 % 2));
        
        // Thus the result of the alive check differs
    }
    
    // Since we're working with division by buffer_size, the difference in quotient mod 2 
    // directly gives us the needed inequality
    
    // Case analysis: whether i is divisible by buffer_size or not
    if i % buffer_size as int == 0 {
        // i = k * buffer_size for some integer k
        // i + buffer_size = (k+1) * buffer_size
        // So (i / buffer_size) % 2 = k % 2  
        // And ((i + buffer_size) / buffer_size) % 2 = (k + 1) % 2
        // These clearly differ
        let k = i / buffer_size as int;
        assert(k % 2 != (k + 1) % 2);
    } else {
        // i = k * buffer_size + r where 0 < r < buffer_size
        // i + buffer_size = (k+1) * buffer_size + r
        // So (i / buffer_size) % 2 = k % 2
        // And ((i + buffer_size) / buffer_size) % 2 = (k + 1) % 2
        // Again these differ
        let k = i / buffer_size as int;
        assert(k % 2 != (k + 1) % 2);
    }
}


}
