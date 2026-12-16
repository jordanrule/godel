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
    let d: int = b as int;
    let q: int = x / d;
    let r: int = x % d;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x, d);
    assert(x == d * q + r);
    assert(0 <= r && r < d);
    assert(d * q == q * d) by (nonlinear_arith);
    assert((q + 1) * d == q * d + d) by (nonlinear_arith);
    assert(x + d == d * q + r + d);
    assert(d * q + r + d == q * d + r + d);
    assert(q * d + r + d == (q * d + d) + r);
    assert(x + d == (q + 1) * d + r);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_div(
        x + d,
        d,
        q + 1,
        r,
    );
    assert((x + d) / d == q + 1);
}

pub proof fn log_entry_alive_value_wrap_around(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{
}


}
