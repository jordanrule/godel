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
    assert(buffer_size as int > 0);
    let offset = buffer_size as int;
    let val1 = log_entry_alive_value(i, buffer_size);
    let val2 = log_entry_alive_value(i + offset, buffer_size);

    // The key observation is that adding buffer_size to the logical index
    // flips the parity of the quotient (i / buffer_size) % 2.
    // This is because (i + buffer_size) / buffer_size = i / buffer_size + 1.
    // So the expression ((i + buffer_size) / buffer_size) % 2 will be:
    // (i / buffer_size + 1) % 2 = ((i / buffer_size) % 2 + 1) % 2
    // which is different from (i / buffer_size) % 2.

    // Case distinction based on whether i / buffer_size is even or odd:
    // If (i / buffer_size) % 2 == 0, then val1 == true.
    // Then (i / buffer_size + 1) % 2 == 1, so val2 == false.
    // Similarly if (i / buffer_size) % 2 == 1, then val1 == false.
    // Then (i / buffer_size + 1) % 2 == 0, so val2 == true.

    // Let's express this formally.
    let q1 = i / offset;
    let q2 = (i + offset) / offset;

    assert(q2 == q1 + 1);
    assert((q1 + 1) % 2 == (q1 % 2 + 1) % 2);

    // Now we can conclude that val1 != val2
    assert(val1 == ((q1 % 2) == 0));
    assert(val2 == ((q2 % 2) == 0));
    assert((q2 % 2) == ((q1 + 1) % 2));
    assert((q1 % 2 + 1) % 2 != (q1 % 2));
    assert(val1 != val2);
}


}
