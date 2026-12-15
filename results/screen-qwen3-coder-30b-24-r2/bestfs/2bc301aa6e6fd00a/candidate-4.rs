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
    let half_size = buffer_size as int / 2;
    let quotient_i = i / buffer_size as int;
    let remainder_i = i % buffer_size as int;
    let quotient_i_plus_size = (i + buffer_size as int) / buffer_size as int;
    let remainder_i_plus_size = (i + buffer_size as int) % buffer_size as int;

    // The key observation: when we add buffer_size to i, the quotient increases by 1
    // and the remainder stays the same. So:
    //   quotient_i_plus_size = quotient_i + 1
    //   remainder_i_plus_size = remainder_i
    assert(quotient_i_plus_size == quotient_i + 1);
    assert(remainder_i_plus_size == remainder_i);

    // Now compute the two values:
    let val1 = quotient_i % 2;
    let val2 = quotient_i_plus_size % 2;

    // Since quotient_i_plus_size = quotient_i + 1, we have:
    //   val1 = quotient_i % 2
    //   val2 = (quotient_i + 1) % 2
    // These differ by 1 mod 2, so they are different.
    assert(val1 != val2);

    // Therefore, the two values of log_entry_alive_value are different.
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
