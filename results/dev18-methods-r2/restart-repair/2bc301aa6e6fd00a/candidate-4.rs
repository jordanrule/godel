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
    
    // Case analysis on whether logical1 / buffer_size is even or odd
    let quotient1 = logical1 / buffer_size;
    let quotient2 = logical2 / buffer_size;
    
    // The key insight is that quotient2 = quotient1 + 1
    assert(quotient2 == quotient1 + 1) by {
        reveal(log_entry_alive_value);
        // Since logical2 = logical1 + buffer_size, we have:
        // quotient2 = (logical1 + buffer_size) / buffer_size = quotient1 + 1
        // This holds because integer division is monotonic.
    };
    
    // Now analyze parity of quotient1 and quotient2
    let parity1 = quotient1 % 2;
    let parity2 = quotient2 % 2;
    
    // We know quotient2 = quotient1 + 1, so:
    // If quotient1 is even, then quotient2 is odd, and vice versa
    assert(parity1 != parity2) by {
        assert(quotient2 == quotient1 + 1);
        // For any integer n, n % 2 != (n+1) % 2
        // Because if n is even, n+1 is odd, and vice versa.
        // This can be proven directly:
        // Let n = 2*k for some integer k, then n+1 = 2*k + 1, so
        // n % 2 = 0, (n+1) % 2 = 1
        // Similarly, if n = 2*k+1, then n % 2 = 1, (n+1) % 2 = 0
        // So always n % 2 != (n+1) % 2
        assert(quotient1 % 2 != (quotient1 + 1) % 2);
    };
    
    // Since parity1 != parity2, we have:
    // log_entry_alive_value(logical1) = parity1 == 0
    // log_entry_alive_value(logical2) = parity2 == 0
    // Therefore they are different.
    assert(log_entry_alive_value(logical1, buffer_size) != log_entry_alive_value(logical2, buffer_size));
}


}
