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

proof fn godel_subgoal_0(q: int)
    ensures
        0 <= q % 2 && q % 2 < 2,
{
    assert(q % 2 == 0 || q % 2 == 1);
}

proof fn godel_subgoal_1(q: int)
    ensures
        ((q + 1) % 2 == 0) != (q % 2 == 0),
{
    godel_subgoal_0(q);
    godel_subgoal_0(q + 1);
    assert(0 <= q % 2 && q % 2 < 2);
    assert(0 <= (q + 1) % 2 && (q + 1) % 2 < 2);
    assert((q + 1) % 2 == (q % 2 + 1) % 2);
    if q % 2 == 0 {
        assert((q + 1) % 2 == 1);
    } else {
        assert(q % 2 == 1);
        assert((q + 1) % 2 == 0);
    }
}

proof fn godel_subgoal_2(i: int, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        (i + (buffer_size as int)) / (buffer_size as int)
            == i / (buffer_size as int) + 1,
{
    let b: int = buffer_size as int;
    let q: int = i / b;
    let r: int = i % b;
    assert(b > 0);
    assert(0 <= r && r < b);
    assert(q == i / b);
    assert(r == i % b);
    assert(i == q * b + r) by (nonlinear_arith);
    assert(i + b == (q + 1) * b + r) by (nonlinear_arith);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_div(
        i + b, b, q + 1, r
    );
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
