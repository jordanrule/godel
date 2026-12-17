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

proof fn godel_subgoal_0(i: int, b: int)
    requires
        b > 0,
    ensures
        (i + b) / b == i / b + 1,
{
    let q = i / b;
    let r = i % b;
    assert(i == q * b + r) by {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(i, b, q, r);
    }
    assert(0 <= r && r < b);
    assert(i + b == q * b + (r + b));
    assert(0 <= r + b && r + b < 2 * b);
    assert((r + b) / b == 1) by {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(r + b, b, 1, r);
    }
    assert((i + b) / b == (q * b + (r + b)) / b);
    assert((q * b + (r + b)) / b == q + (r + b) / b);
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
