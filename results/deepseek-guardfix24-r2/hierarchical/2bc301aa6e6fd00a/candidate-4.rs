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
    let q: int = i / d;
    let r: int = i % d;
    assert(d > 0);
    assert(0 <= r && r < d);
    assert(i == d * q + r) by {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(i, d);
    }
    assert(i + d == d * q + r + d);
    assert(d * q + r + d == d * q + d + r);
    assert(d * q + d == d * (q + 1));
    assert(i + d == d * (q + 1) + r);
    assert(d * (q + 2) == d * (q + 1) + d);
    assert(d * (q + 1) + r < d * (q + 1) + d);
    assert(d * (q + 1) + r < d * (q + 2));
    assert(i + d == (q + 1) * d + r);
    assert((i + d) / d == q + 1) by {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_div(
            i + d, d, q + 1, r,
        );
    }
}

pub proof fn log_entry_alive_value_wrap_around(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{
}


}
