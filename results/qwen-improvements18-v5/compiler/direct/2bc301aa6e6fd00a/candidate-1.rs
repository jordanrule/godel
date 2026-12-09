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
    
    // Since logical2 = logical1 + buffer_size, we have:
    // quotient2 = (logical1 + buffer_size) / buffer_size = quotient1 + 1
    assert(quotient2 == quotient1 + 1) by {
        reveal(log_entry_alive_value);
        // The proof relies on the fact that (logical1 + buffer_size) / buffer_size = logical1 / buffer_size + 1
        // This is true for integer division when buffer_size > 0
        assert((logical1 + buffer_size as int) / buffer_size as int == logical1 / buffer_size as int + 1);
    };

    // The alive value depends on (quotient % 2)
    let alive1 = (quotient1 % 2) == 0;
    let alive2 = (quotient2 % 2) == 0;

    // Since quotient2 = quotient1 + 1, we have:
    // if quotient1 is even, quotient2 is odd, and vice versa
    assert(alive1 != alive2) by {
        reveal(log_entry_alive_value);
        // If quotient1 is even, then quotient1 % 2 == 0, so alive1 is true.
        // If quotient1 is odd, then quotient1 % 2 == 1, so alive1 is false.
        // Since quotient2 = quotient1 + 1, if quotient1 is even, quotient2 is odd,
        // so (quotient2 % 2) == 1, making alive2 false.
        // Conversely, if quotient1 is odd, quotient2 is even, so alive2 is true.
        // Therefore, alive1 and alive2 are always different.
        assert(quotient1 % 2 == 0 ==> quotient2 % 2 == 1);
        assert(quotient1 % 2 == 1 ==> quotient2 % 2 == 0);
        assert(quotient1 % 2 == 0 <==> alive1);
        assert(quotient2 % 2 == 0 <==> alive2);
    };

    assert(log_entry_alive_value(logical1, buffer_size) != log_entry_alive_value(logical2, buffer_size));
}


}
