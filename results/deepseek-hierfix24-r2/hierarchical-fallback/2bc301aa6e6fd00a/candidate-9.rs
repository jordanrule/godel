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
        (i + (b as int)) / (b as int) == i / (b as int) + 1,
{
    let bi: int = b as int;
    let q: int = i / bi;
    let r: int = i % bi;
    assert(0 < bi);
    assert(i == q * bi + r);
    assert(0 <= r < bi);
    assert(i + bi == (q + 1) * bi + r) by (nonlinear_arith);

    assert(bi % bi == 0);
    vstd::arithmetic::div_mod::lemma_mod_adds(i, bi, bi);
    assert((i + bi) % bi == r);

    assert(i + bi == ((i + bi) / bi) * bi + ((i + bi) % bi));
    assert(((i + bi) / bi) * bi == (q + 1) * bi) by (nonlinear_arith);
    assert((i + bi) / bi == q + 1) by (nonlinear_arith);
}

pub proof fn log_entry_alive_value_wrap_around(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{
}


}
