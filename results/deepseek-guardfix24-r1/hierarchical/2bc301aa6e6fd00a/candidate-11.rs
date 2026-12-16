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

proof fn godel_subgoal_1(i: int, b: nat)
    requires
        b > 0,
    ensures
        i == (i / (b as int)) * (b as int) + (i % (b as int))
            && 0 <= i % (b as int)
            && i % (b as int) < (b as int),
{
    let d: int = b as int;
    assert(d > 0);
    assert(0 <= i % d);
    assert(i % d < d);
    assert(i == d * (i / d) + i % d);
    assert(d * (i / d) == (i / d) * d) by(nonlinear_arith);
    assert(i == (i / d) * d + i % d);
    assert(i % d == i - d * (i / d));
}

pub proof fn log_entry_alive_value_wrap_around(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{
}


}
