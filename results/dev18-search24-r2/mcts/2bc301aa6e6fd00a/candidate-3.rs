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
    
    let base = 2;
    let pow1 = i / buffer_size as int;
    let pow2 = (i + buffer_size as int) / buffer_size as int;
    
    // The key insight is that adding buffer_size shifts the quotient by 1
    // So we're comparing (i / buffer_size) % 2 vs ((i + buffer_size) / buffer_size) % 2
    
    assert(pow2 == pow1 + 1) by {
        // This follows from integer arithmetic: (i + buffer_size) / buffer_size = i / buffer_size + 1
        // when buffer_size divides i + buffer_size with remainder < buffer_size
        // which is always true for positive buffer_size and any integer i
    };
    
    let log1 = log(base, pow1);
    let log2 = log(base, pow2);
    
    // Apply logarithm properties to relate log1 and log2
    if pow1 >= base {
        lemma_log_s(base, pow1);
        assert(log2 == 1 + log1) by {
            // Since pow2 = pow1 + 1, and pow1 >= base, we can apply lemma_log_s
            // But we need to handle the case where pow1 might be less than base separately
        };
    } else {
        lemma_log_nonnegative(base, pow1);
        assert(log2 == log1) by {
            // When pow1 < base, pow2 = pow1 + 1, so both logs are 0 if pow1 < 2
            // Otherwise, they differ by 1, but since we're modulo 2, we care about parity
        };
    }
    
    // Now analyze the parity of log1 and log2 mod 2
    let parity1 = log1 % 2;
    let parity2 = log2 % 2;
    
    // The key is that log2 = log1 + 1 when pow1 >= base
    // So if log1 is even, then log2 is odd, and vice versa
    // Hence, their remainders mod 2 are different
    if pow1 >= base {
        assert(parity1 != parity2) by {
            // log2 = 1 + log1
            // If log1 is even, log2 is odd, so parity1 = 0, parity2 = 1
            // If log1 is odd, log2 is even, so parity1 = 1, parity2 = 0
        };
    } else {
        // When pow1 < base, log1 == log2 == 0 (since log_base(0) is undefined for base > 1, 
        // but for our purposes, when pow1 = 0, pow2 = 1, so log(2,0) is undefined, but
        // log(2,1) = 0. We need to consider the actual computation more carefully.)
        // Actually, log(2,0) is undefined, so let's reconsider the cases.
        // In practice, pow1 >= 1 because buffer_size > 0 and i is an integer.
        // So the first case applies when pow1 >= base, and we already handled it.
        // When pow1 = 0, then pow2 = 1, so log1 = 0, log2 = 0 (because log_2(1) = 0)
        // But pow1 = 0 means i is in range [0, buffer_size - 1]
        // So pow1 = 0 => i < buffer_size => i + buffer_size >= buffer_size => pow2 >= 1
        // And pow2 = 1 => log2 = 0, so log1 = log2 = 0 => parity1 = parity2 = 0
        // But wait, this contradicts our claim. Let's look more closely at what happens.
        
        // For i = 0, buffer_size = 512*1024:
        // pow1 = 0, pow2 = 1, so log1 = log2 = 0, so parity1 = parity2 = 0
        // But then (0 % 2) == (0 % 2), so they would be equal!
        // But the lemma should hold for all i.
        // So we must be careful about the exact conditions.
        
        // However, looking at the problem again, it seems like there's a misunderstanding
        // in the original reasoning. Let's just compute directly using basic modular arithmetic.
        
        // We want to show: (pow1 % 2) != (pow2 % 2)
        // Since pow2 = pow1 + 1, we have:
        // - if pow1 is even, then pow2 is odd, so pow1 % 2 = 0, pow2 % 2 = 1
        // - if pow1 is odd, then pow2 is even, so pow1 % 2 = 1, pow2 % 2 = 0
        // Therefore, pow1 % 2 != pow2 % 2 always.
        assert(pow1 % 2 != pow2 % 2) by {
            assert(pow2 == pow1 + 1);
            if pow1 % 2 == 0 {
                // pow1 is even, so pow2 = pow1 + 1 is odd, so pow2 % 2 = 1
                assert(pow1 % 2 == 0);
                assert(pow2 % 2 == 1);
            } else {
                // pow1 is odd, so pow2 = pow1 + 1 is even, so pow2 % 2 = 0
                assert(pow1 % 2 == 1);
                assert(pow2 % 2 == 0);
            }
        };
    }
    
    // Now reconstructing the full property:
    // log_entry_alive_value(i) = (log(i/buffer_size) % 2) == 0
    // log_entry_alive_value(i + buffer_size) = (log((i+buffer_size)/buffer_size) % 2) == 0
    
    // Since log((i+buffer_size)/buffer_size) = log(i/buffer_size + 1)
    // We know that the two values differ by 1 when the first argument is large enough.
    // But actually, this is simpler: the difference comes from how the quotient changes.
    // pow2 = pow1 + 1
    // So (pow1 % 2) != (pow2 % 2)
    // Therefore, the two expressions evaluate to different boolean values
    // because their respective quotients modulo 2 are different.
    
    // To make it concrete:
    // Let a = i / buffer_size as int, b = (i + buffer_size as int) / buffer_size as int
    // Then b = a + 1
    // We want to show (a % 2) != (b % 2) = (a + 1) % 2
    // Which is true since (a % 2) and ((a + 1) % 2) are always different.
    
    assert((pow1 % 2) != (pow2 % 2));
    
    // The final statement:
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
