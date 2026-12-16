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

proof fn godel_subgoal_0(i: int, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        (i + (buffer_size as int)) / (buffer_size as int)
            == i / (buffer_size as int) + 1,
{
    let b: int = buffer_size as int;
    assert(b > 0);
    let q: int = i / b;
    let r: int = i - q * b;
    assert(q * b <= i);
    assert(i < (q + 1) * b);
    assert(0 <= r);
    assert(r < b);
    assert(i == q * b + r);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(i, b, q, r);
    assert(r == i % b);
    assert(i + b == (q + 1) * b + r);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_div(i + b, b, q + 1, r);
    assert((i + b) / b == q + 1);
}

pub proof fn log_entry_alive_value_wrap_around(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{
}


}
