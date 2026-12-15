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
    let remainder1 = quotient1 % 2;
    let remainder2 = quotient2 % 2;
    
    // Since logical2 = logical1 + buffer_size, we have:
    // quotient2 = (logical1 + buffer_size) / buffer_size = quotient1 + 1
    assert(quotient2 == quotient1 + 1) by {
        // Direct arithmetic reasoning
        assert((logical1 + buffer_size as int) / (buffer_size as int) == quotient1 + 1);
    };
    
    // Now we analyze the parity of quotient1 and quotient2
    // quotient2 = quotient1 + 1, so their parities are different
    assert(remainder1 != remainder2) by {
        // If quotient1 is even, then quotient2 is odd, and vice versa
        // So remainder1 = quotient1 % 2 and remainder2 = (quotient1 + 1) % 2
        // If quotient1 % 2 == 0, then (quotient1 + 1) % 2 == 1
        // If quotient1 % 2 == 1, then (quotient1 + 1) % 2 == 0
        assert(quotient1 % 2 == remainder1);
        assert((quotient1 + 1) % 2 == remainder2);
        assert(quotient1 % 2 != (quotient1 + 1) % 2);
        assert(remainder1 != remainder2);
    };

    // Therefore, log_entry_alive_value(logical1) != log_entry_alive_value(logical2)
    assert(log_entry_alive_value(logical1, buffer_size) != log_entry_alive_value(logical2, buffer_size));
}


}
