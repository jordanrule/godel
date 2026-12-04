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
        buffer_size == LOG_SIZE,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{
    reveal(log_entry_alive_value);
    let i_plus_buffer = i + (buffer_size as int);
    let quotient1 = i / buffer_size as int;
    let quotient2 = i_plus_buffer / buffer_size as int;
    let remainder1 = i % buffer_size as int;
    let remainder2 = i_plus_buffer % buffer_size as int;

    assert(quotient2 == quotient1 + 1) by {
        reveal(log_entry_alive_value);
        // Since i_plus_buffer = i + buffer_size, we have:
        // quotient2 = (i + buffer_size) / buffer_size = i / buffer_size + buffer_size / buffer_size = quotient1 + 1
        // This is true because integer division distributes over addition in this case.
        // The key fact is that buffer_size / buffer_size = 1.
        assert((i_plus_buffer / buffer_size as int) == (i / buffer_size as int + 1));
    }
    assert(remainder2 == remainder1) by {
        reveal(log_entry_alive_value);
        // Since i_plus_buffer = i + buffer_size, we have:
        // remainder2 = (i + buffer_size) % buffer_size = (i % buffer_size) + (buffer_size % buffer_size)
        // Since buffer_size % buffer_size == 0, we get remainder2 = i % buffer_size = remainder1.
        assert((i_plus_buffer % buffer_size as int) == (i % buffer_size as int));
    }
    assert((quotient2 % 2) == ((quotient1 + 1) % 2)) by {
        // Quotient2 = quotient1 + 1, so their remainders mod 2 differ.
        assert(quotient1 % 2 != (quotient1 + 1) % 2);
        // This is a standard property of consecutive integers.
        assert((quotient2 % 2) == ((quotient1 + 1) % 2));
    }
    assert((quotient1 % 2) != ((quotient1 + 1) % 2));
    assert((quotient1 % 2) == ((quotient2 % 2) + 1) % 2) by {
        // quotient2 = quotient1 + 1, so quotient2 % 2 = (quotient1 + 1) % 2
        // And we know that (quotient1 + 1) % 2 = (quotient1 % 2 + 1) % 2
        // So quotient2 % 2 = (quotient1 % 2 + 1) % 2
        // Which means quotient1 % 2 = (quotient2 % 2 + 1) % 2
        assert((quotient2 % 2) == ((quotient1 + 1) % 2));
        assert((quotient1 % 2) == ((quotient2 % 2) + 1) % 2);
    }
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i_plus_buffer, buffer_size));
}

}