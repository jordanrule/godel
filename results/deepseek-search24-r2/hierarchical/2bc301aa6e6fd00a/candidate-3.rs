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
    let d: int = b as int;
    assert(d > 0);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(i, d);
    assert(i == d * (i / d) + (i % d));
    assert(0 <= i % d && i % d < d);
    assert(i + d == ((i / d) + 1) * d + i % d);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_div(
        i + d,
        d,
        (i / d) + 1,
        i % d,
    );
    assert((i + d) / d == (i / d) + 1);
}

pub proof fn log_entry_alive_value_wrap_around(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{
}


}
