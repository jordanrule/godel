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

proof fn godel_subgoal_1(i: int, b: int)
    requires
        b > 0,
    ensures
        (i + b) / b == i / b + 1,
{
    let q = i / b;
    let r = i % b;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(i, b);
    assert(i == b * q + r);
    assert(0 <= r && r < b);
    assert(b * (q + 1) == b * q + b) by (nonlinear_arith);
    assert(i + b == b * (q + 1) + r);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(i + b, b, q + 1, r);
}

proof fn godel_subgoal_2(q: int)
    ensures
        (q % 2 == 0) != ((q + 1) % 2 == 0),
{
    let r = q % 2;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(q, 2);
    assert(q == 2 * (q / 2) + r);
    assert(0 <= r && r < 2);
    if r == 0 {
        assert(q + 1 == 2 * (q / 2) + 1);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(q + 1, 2, q / 2, 1);
        assert((q + 1) % 2 == 1);
    } else {
        assert(r == 1);
        assert(q == 2 * (q / 2) + 1);
        assert(q + 1 == 2 * (q / 2) + 2);
        assert(2 * (q / 2 + 1) == 2 * (q / 2) + 2) by (nonlinear_arith);
        assert(q + 1 == 2 * (q / 2 + 1) + 0);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(q + 1, 2, q / 2 + 1, 0);
        assert((q + 1) % 2 == 0);
    }
}

pub proof fn log_entry_alive_value_wrap_around(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{

    let b: int = buffer_size as int;
    assert(b > 0);
    godel_subgoal_1(i, b);
    assert((i + b) / b == i / b + 1);
    godel_subgoal_2(i / b);
    assert((i / b % 2 == 0) != ((i / b + 1) % 2 == 0));
    assert(log_entry_alive_value(i, buffer_size) == ((i / b) % 2 == 0));
    assert(log_entry_alive_value(i + (buffer_size as int), buffer_size) == (((i + b) / b) % 2 == 0));
    assert((((i + b) / b) % 2 == 0) == (((i / b + 1) % 2) == 0));
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));

}


}
