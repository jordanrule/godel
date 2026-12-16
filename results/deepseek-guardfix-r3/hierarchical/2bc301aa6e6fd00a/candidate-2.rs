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

proof fn godel_subgoal_0(i: int, b: nat)
    requires
        b > 0,
    ensures
        (i + b as int) / (b as int) == i / (b as int) + 1,
{
    let bi: int = b as int;
    assert(0 < bi);
    assert(i == (i / bi) * bi + (i % bi)) by {
        assert(i / bi == i / bi);
    }
    assert(0 <= i % bi);
    assert(i % bi < bi);
    assert(i + bi == ((i / bi) + 1) * bi + (i % bi)) by {
        assert(i + bi == (i / bi) * bi + (i % bi) + bi);
    }
    assert((((i / bi) + 1) * bi + (i % bi)) / bi == (i / bi) + 1);
}

pub proof fn log_entry_alive_value_wrap_around(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{
}


}
