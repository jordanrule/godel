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
assert((i + buffer_size as int) / (buffer_size as int) == i / (buffer_size as int) + 1) by {
    let b: int = buffer_size as int;
    assert(i == (i / b) * b + i % b);
    assert(0 <= i % b < b);
    let q: int = i / b;
    let r: int = i % b;
    assert(i == q * b + r);
    assert((q + 1) * b == q * b + b);
    assert(i + b == (q + 1) * b + r);
}
assert(((i / (buffer_size as int)) % 2 == 0) != (((i / (buffer_size as int) + 1) % 2) == 0));
assert(log_entry_alive_value(i, buffer_size) == (((i / buffer_size as int) % 2) == 0));
assert(log_entry_alive_value(i + (buffer_size as int), buffer_size) == ((((i + buffer_size as int) / buffer_size as int) % 2) == 0));
assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
