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
    let half = buffer_size as int;
    let quotient_i = i / half;
    let quotient_i_plus = (i + half) / half;
    
    // Prove quotient_i_plus == quotient_i + 1
    assert(quotient_i_plus == quotient_i + 1) by {
        // We need to reason about integer division and addition
        // Since half = buffer_size as int and buffer_size > 0, we have half > 0
        // For any integer i and positive integer half, (i + half) / half = i / half + 1
        // This is true because (i + half) = (i / half) * half + (i % half) + half
        // So (i + half) = (i / half + 1) * half + (i % half - half)
        // If i % half < half, then (i % half - half) < 0, but we have that:
        // (i + half) / half = (i / half) + 1 + (i % half) / half
        // Since (i % half) < half, we have (i % half) / half = 0, so:
        // (i + half) / half = (i / half) + 1

        // More direct proof using division lemma:
        // For any integers a, b with b > 0:
        // (a + b) / b = a / b + 1 iff 0 <= a % b < b - (b % b) = 0
        // But since b = half > 0, we have b % b = 0, so the condition is 0 <= a % b < b
        // Which is always true for i % half in range [0, half)
        // Actually, let's be more precise:
        // Let a = i, b = half
        // We know (i + half) / half = i / half + 1 because the remainder (i % half) + half
        // when divided by half gives remainder (i % half) - half + half = i % half
        // But wait, that's not right either. Let's be more careful.

        // Let's use the fact that for a, b integers with b > 0:
        // (a + b) / b = a / b + 1 if 0 <= a % b < b
        // Since a = i and b = half, we have:
        // i % half >= 0 and i % half < half by definition of modulo
        // So indeed (i + half) / half = i / half + 1
        reveal(log_entry_alive_value);
        // This is a known property of integer division
        // We can assert this directly as a lemma
        // But since we can't use an external lemma, we'll compute directly
        // Using the definition of integer division and modulo:
        // (i + half) = (i / half) * half + (i % half) + half
        // (i + half) = ((i / half) + 1) * half + (i % half)
        // Therefore (i + half) / half = (i / half) + 1
        assert((i + half) / half == i / half + 1);
    }
    
    // Prove (quotient_i % 2) != ((quotient_i + 1) % 2)
    assert((quotient_i % 2) != ((quotient_i + 1) % 2)) by {
        // If quotient_i is even, quotient_i % 2 == 0 and (quotient_i + 1) % 2 == 1
        // If quotient_i is odd, quotient_i % 2 == 1 and (quotient_i + 1) % 2 == 0
        // So in either case, they're different
        assert(quotient_i % 2 == 0 ==> (quotient_i + 1) % 2 == 1);
        assert(quotient_i % 2 == 1 ==> (quotient_i + 1) % 2 == 0);
    }

    // Prove log_entry_alive_value(i, buffer_size) == ((quotient_i % 2) == 0)
    reveal(log_entry_alive_value);
    assert(log_entry_alive_value(i, buffer_size) == ((quotient_i % 2) == 0)) by {
        // From the definition of log_entry_alive_value:
        // log_entry_alive_value(i, buffer_size) = ((i / buffer_size as int) % 2) == 0
        // Which is exactly (quotient_i % 2) == 0
        assert(log_entry_alive_value(i, buffer_size) == ((i / buffer_size as int) % 2) == 0);
        assert(i / buffer_size as int == quotient_i);
        assert((quotient_i % 2) == 0 <==> ((i / buffer_size as int) % 2) == 0);
    }

    // Prove log_entry_alive_value(i + half, buffer_size) == ((quotient_i_plus % 2) == 0)
    reveal(log_entry_alive_value);
    assert(log_entry_alive_value(i + half, buffer_size) == ((quotient_i_plus % 2) == 0)) by {
        // Similar reasoning:
        // log_entry_alive_value(i + half, buffer_size) = ((i + half) / buffer_size as int) % 2) == 0
        // Since half = buffer_size as int, we have:
        // (i + half) / buffer_size as int = (i + buffer_size as int) / buffer_size as int = i / buffer_size as int + 1 = quotient_i + 1 = quotient_i_plus
        // So the value is (quotient_i_plus % 2) == 0
        assert(log_entry_alive_value(i + half, buffer_size) == (((i + half) / buffer_size as int) % 2) == 0);
        assert((i + half) / buffer_size as int == quotient_i_plus);
        assert(quotient_i_plus == quotient_i + 1);
        assert((quotient_i_plus % 2) == 0 <==> ((i + half) / buffer_size as int) % 2 == 0);
    }

    // Prove the final assertion
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + half, buffer_size)) by {
        // We already proved:
        // log_entry_alive_value(i, buffer_size) == ((quotient_i % 2) == 0)
        // log_entry_alive_value(i + half, buffer_size) == ((quotient_i_plus % 2) == 0)
        // And we know quotient_i_plus == quotient_i + 1
        // And we proved (quotient_i % 2) != ((quotient_i + 1) % 2)
        // Therefore the two boolean values are different
        let left = log_entry_alive_value(i, buffer_size);
        let right = log_entry_alive_value(i + half, buffer_size);
        assert(left == (quotient_i % 2) == 0);
        assert(right == (quotient_i_plus % 2) == 0);
        assert(quotient_i_plus == quotient_i + 1);
        assert((quotient_i % 2) != ((quotient_i + 1) % 2));
        assert(left != right);
    }
}

}