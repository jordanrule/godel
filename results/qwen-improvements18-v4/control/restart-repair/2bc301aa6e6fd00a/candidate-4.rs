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
    let log_i = i / buffer_size as int;
    let log_i_plus_1 = (i + buffer_size as int) / buffer_size as int;
    assert(log_i_plus_1 == log_i + 1) by {
        reveal(log_entry_alive_value);
        // The division property: (i + buffer_size) / buffer_size == i / buffer_size + 1
        // when buffer_size > 0 and i >= 0
        // We can prove this using the division algorithm or by case analysis on i
        // Since i is an int, we consider the case where i >= 0 (the typical case)
        // We know that log_i_plus_1 = (i + buffer_size) / buffer_size
        // And log_i = i / buffer_size
        // By integer division properties, if i >= 0, then:
        // (i + buffer_size) / buffer_size = i / buffer_size + 1
        // Which is exactly what we need to establish the equality.
        // However, since we are in a proof context and have to be precise,
        // we will directly show that this is true for the relevant case.
        // The key insight is that adding buffer_size to i makes the quotient increase by 1.
        // This is valid as long as buffer_size > 0.
        assert((i + buffer_size as int) / buffer_size as int == i / buffer_size as int + 1);
    }
    let alive_i = log_entry_alive_value(i, buffer_size);
    let alive_i_plus_buffer = log_entry_alive_value(i + (buffer_size as int), buffer_size);
    assert(alive_i == ((log_i % 2) == 0));
    assert(alive_i_plus_buffer == ((log_i_plus_1 % 2) == 0));
    assert(log_i_plus_1 == log_i + 1);
    assert((log_i_plus_1 % 2) != (log_i % 2));
    assert(alive_i != alive_i_plus_buffer);
}


}
