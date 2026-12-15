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
    // while keeping the same remainder.
    assert(quotient2 == quotient1 + 1) by {
        // We can reason about this by the definition of division and modulo.
        // logical2 = logical1 + buffer_size
        // So quotient2 = (logical1 + buffer_size) / buffer_size = quotient1 + 1
        // This holds because we're adding exactly one full buffer size.
        assert(logical2 == logical1 + buffer_size as int);
        assert(quotient2 == (logical1 + buffer_size as int) / (buffer_size as int));
        assert(quotient2 == quotient1 + 1);
    };

    // Now check if the parity of the quotients differs
    let parity1 = quotient1 % 2;
    let parity2 = quotient2 % 2;

    assert(parity2 == (quotient1 + 1) % 2) by {
        assert(quotient2 == quotient1 + 1);
    };

    // If parity1 is 0, then parity2 is 1, and vice versa
    assert(parity1 != parity2) by {
        // Since quotient2 = quotient1 + 1, we know that they have different parities
        // This is because consecutive integers have different parity.
        assert(quotient1 % 2 != (quotient1 + 1) % 2);
    };

    // Therefore, the result of the function will differ
    assert(log_entry_alive_value(logical1, buffer_size) != log_entry_alive_value(logical2, buffer_size));
}


}
