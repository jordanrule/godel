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
    let offset = buffer_size as int;
    let val1 = log_entry_alive_value(i, buffer_size);
    let val2 = log_entry_alive_value(i + offset, buffer_size);

    // The key insight is that adding buffer_size to i changes the quotient
    // when dividing by buffer_size, which flips the parity of the quotient.
    // Specifically: (i + buffer_size) / buffer_size = i / buffer_size + 1
    // So the parity of (i / buffer_size) and ((i + buffer_size) / buffer_size) differ.

    // Let's show that the two values differ by examining the parity of quotients.
    assert(val1 == ((i / buffer_size) % 2 == 0));
    assert(val2 == (((i + offset) / buffer_size) % 2 == 0));

    // Show that (i + buffer_size) / buffer_size = i / buffer_size + 1
    // This follows from integer division properties.
    assert((i + offset) / buffer_size == i / buffer_size + 1);

    // Now we can reason about the parity of the quotients:
    // If (i / buffer_size) is even, then (i / buffer_size + 1) is odd, and vice versa.
    // Therefore, the parity of the two terms differs, so val1 != val2.
    assert((i / buffer_size) % 2 != (i / buffer_size + 1) % 2);
    assert(val1 != val2);
}


}
