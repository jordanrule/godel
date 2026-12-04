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
    let i_plus_buffer = i + (buffer_size as int);
    let quotient1 = i / buffer_size as int;
    let quotient2 = i_plus_buffer / buffer_size as int;
    let remainder1 = i % buffer_size as int;
    let remainder2 = i_plus_buffer % buffer_size as int;

    assert(quotient2 == quotient1 + 1);
    assert(remainder2 == remainder1);
    assert((quotient2 % 2) == ((quotient1 + 1) % 2));
    assert((quotient1 % 2) != ((quotient1 + 1) % 2));
    assert((quotient1 % 2) == ((quotient2 % 2) + 1) % 2);
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i_plus_buffer, buffer_size));
}


}
