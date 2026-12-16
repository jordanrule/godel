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
let b: int = buffer_size as int;
assert(b > 0);
vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(1, i, b);
assert((b * 1 + i) % b == i % b);
assert((i + b) % b == i % b);
assert(0 <= i % b && i % b < b);
assert(i % b == i - (i / b) * b);
assert(i == (i / b) * b + (i % b));
assert(i + b == ((i / b) + 1) * b + (i % b));
assert((i + b) / b == i / b + 1);
assert(log_entry_alive_value(i, buffer_size) == (((i / b) % 2) == 0));
assert(log_entry_alive_value(i + (buffer_size as int), buffer_size) == ((((i / b) + 1) % 2) == 0));
assert((i / b) % 2 == 0 || (i / b) % 2 == 1);
if (i / b) % 2 == 0 {
    assert(((i / b) + 1) % 2 == 1);
    assert(log_entry_alive_value(i, buffer_size));
    assert(!log_entry_alive_value(i + (buffer_size as int), buffer_size));
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
} else {
    assert((i / b) % 2 == 1);
    assert(((i / b) + 1) % 2 == 0);
    assert(!log_entry_alive_value(i, buffer_size));
    assert(log_entry_alive_value(i + (buffer_size as int), buffer_size));
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}
}


}
