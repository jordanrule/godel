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
        // The quotient of (logical1 + buffer_size) divided by buffer_size is quotient1 + 1
        // because buffer_size divides evenly into the added amount
    };
    
    // Now, we analyze the parity of the quotients to determine the result of log_entry_alive_value
    let parity1 = quotient1 % 2;
    let parity2 = quotient2 % 2;
    
    // The parity of quotient2 should be the opposite of parity1
    assert(parity2 == 1 - parity1) by {
        assert(quotient2 == quotient1 + 1);
        assert(quotient1 % 2 == parity1);
        assert((quotient1 + 1) % 2 == 1 - parity1);
    };
    
    // Since the parity determines the result of log_entry_alive_value,
    // and the parities are different, the values of log_entry_alive_value are different
    assert(log_entry_alive_value(logical1, buffer_size) != log_entry_alive_value(logical2, buffer_size));
}


}
