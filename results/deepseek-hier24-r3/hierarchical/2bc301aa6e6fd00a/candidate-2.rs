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

proof fn godel_subgoal_0(x: int, b: nat)
    requires
        b > 0,
    ensures
        (x + b as int) / (b as int) == x / (b as int) + 1,
{
    let q = x / (b as int);
    let r = x % (b as int);
    assert(x == q * (b as int) + r);
    assert(0 <= r && r < b as int);
    assert(x + b as int == (q + 1) * (b as int) + r) by (nonlinear_arith);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_div(
        x + b as int,
        b as int,
        q + 1,
        r,
    );
    assert((x + b as int) / (b as int) == q + 1);
}

pub proof fn log_entry_alive_value_wrap_around(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{
}


}
