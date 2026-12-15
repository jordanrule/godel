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

    // Case distinction on whether i is a multiple of buffer_size
    if remainder1 == 0 {
        // When i is a multiple of buffer_size, we have:
        // logical1 = k * buffer_size for some integer k
        // logical2 = k * buffer_size + buffer_size = (k+1) * buffer_size
        //
        // So:
        // quotient1 = k
        // quotient2 = k + 1
        //
        // Therefore:
        // log_entry_alive_value(logical1) = (k % 2) == 0
        // log_entry_alive_value(logical2) = ((k+1) % 2) == 0
        //
        // Since k and k+1 have different parity, they evaluate to different boolean values.
        assert(quotient1 % 2 != quotient2 % 2);
        assert(log_entry_alive_value(logical1, buffer_size) != log_entry_alive_value(logical2, buffer_size));
    } else {
        // When i is not a multiple of buffer_size, we can show that:
        // quotient1 = floor(i / buffer_size)
        // quotient2 = floor((i + buffer_size) / buffer_size) = quotient1 + 1
        //
        // So:
        // log_entry_alive_value(logical1) = (quotient1 % 2) == 0
        // log_entry_alive_value(logical2) = (quotient2 % 2) == 0
        //
        // Again, quotient1 and quotient2 differ by 1, so they have different parity.
        assert(quotient1 % 2 != quotient2 % 2);
        assert(log_entry_alive_value(logical1, buffer_size) != log_entry_alive_value(logical2, buffer_size));
    }
}


}
