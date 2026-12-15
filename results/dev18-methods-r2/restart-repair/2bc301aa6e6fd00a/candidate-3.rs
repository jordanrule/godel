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

    // The key insight is that adding buffer_size to logical shifts the quotient by 1
    // while keeping the same remainder, which flips the parity of the quotient mod 2
    assert(quotient2 == quotient1 + 1) by {
        reveal(log_entry_alive_value);
        // Since logical2 = logical1 + buffer_size, we have:
        // quotient2 = (logical1 + buffer_size) / buffer_size = quotient1 + 1
        // This holds because we're just adding one more full buffer size
        assert((logical1 + buffer_size as int) / (buffer_size as int) == quotient1 + 1);
    };

    // Now analyze the two values modulo 2
    let parity1 = quotient1 % 2;
    let parity2 = quotient2 % 2;

    assert(parity2 == (quotient1 + 1) % 2) by {
        // Direct computation of modulus arithmetic
        assert((quotient1 + 1) % 2 == 1 - quotient1 % 2) by {
            // We know that for any integer x: (x+1) % 2 == 1 - x % 2
            // because if x is even, then x%2=0 and (x+1)%2=1, and vice versa
            // So we can prove this directly
        };
    };

    assert(parity1 != parity2) by {
        // parity1 = quotient1 % 2
        // parity2 = quotient2 % 2 = (quotient1 + 1) % 2
        // If quotient1 is even, then quotient1 % 2 = 0, so (quotient1 + 1) % 2 = 1
        // If quotient1 is odd, then quotient1 % 2 = 1, so (quotient1 + 1) % 2 = 0
        // Therefore they are always different
        assert(quotient1 % 2 != (quotient1 + 1) % 2);
    };

    // Finally, since log_entry_alive_value checks whether the quotient is even
    // and the quotients differ by 1 (and thus their parities differ), the function values must differ
    assert(log_entry_alive_value(logical1, buffer_size) != log_entry_alive_value(logical2, buffer_size));
}


}
