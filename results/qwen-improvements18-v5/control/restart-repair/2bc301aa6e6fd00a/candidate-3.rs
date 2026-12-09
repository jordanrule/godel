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
    // remainder2 = (logical1 + buffer_size) % buffer_size = remainder1

    assert(quotient2 == quotient1 + 1) by {
        // Use the fact that (a + b) / b = a / b + 1 when a >= 0 and b > 0
        assert(quotient2 * (buffer_size as int) + remainder2 == logical2);
        assert(quotient1 * (buffer_size as int) + remainder1 == logical1);
        assert(logical2 == logical1 + (buffer_size as int));
        assert(remainder2 == remainder1);
        assert(quotient2 == quotient1 + 1);
    };

    // Now we analyze the parity of quotient1 and quotient2:
    // If quotient1 is even, then quotient2 is odd.
    // If quotient1 is odd, then quotient2 is even.
    assert(quotient1 % 2 != quotient2 % 2) by {
        assert(quotient2 == quotient1 + 1);
        assert(quotient1 % 2 != quotient1 % 2);
        assert(quotient1 % 2 != (quotient1 + 1) % 2);
    };

    // Therefore, the parity of (quotient1 % 2) and (quotient2 % 2) differ.
    // This means the result of log_entry_alive_value differs.
    assert(log_entry_alive_value(logical1, buffer_size) != log_entry_alive_value(logical2, buffer_size));
}


}
