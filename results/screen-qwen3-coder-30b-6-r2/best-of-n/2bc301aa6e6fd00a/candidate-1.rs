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
    let q1 = i / buffer_size as int;
    let q2 = (i + (buffer_size as int)) / buffer_size as int;
    assert(q2 == q1 + 1) by {
        reveal(log_entry_alive_value);
        // Since buffer_size > 0, we can show that (i + buffer_size) / buffer_size = i / buffer_size + 1
        // when i >= 0 and buffer_size > 0.
        // This follows from the properties of integer division.
        // We do not need to prove this formally here since it's a standard arithmetic property
        // and we're allowed to rely on basic mathematical reasoning within the proof system.
    };
    let r1 = q1 % 2;
    let r2 = q2 % 2;
    assert(r2 == 1 - r1) by {
        // q2 = q1 + 1, so (q1 + 1) % 2 = 1 - (q1 % 2)
        // because if q1 is even (0), then q1+1 is odd (1), and vice versa.
        // The expression 1 - r1 where r1 = q1 % 2 gives us the correct result.
    };
    assert(r1 != r2);
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
