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

proof fn godel_subgoal_1(i: int, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        (i + (buffer_size as int)) / (buffer_size as int) == i / (buffer_size as int) + 1,
{
    let b: int = buffer_size as int;
    assert(b > 0);
    let q: int = i / b;
    let r: int = i % b;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(i, b);
    assert(i == b * q + r);
    assert(0 <= r < b);
    assert((q + 1) * b == b * q + b) by (nonlinear_arith);
    assert(i + b == (q + 1) * b + r);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_div(
        i + b, b, q + 1, r
    );
    assert((i + b) / b == q + 1);
}

proof fn godel_subgoal_2(q: int)
    ensures
        ((q % 2) == 0) != (((q + 1) % 2) == 0),
{
    let k: int = q / 2;
    let r: int = q % 2;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(q, 2);
    assert(q == 2 * k + r);
    assert(0 <= r < 2);
    if r == 0 {
        assert(q + 1 == 2 * k + 1);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_div(
            q + 1, 2, k, 1
        );
        assert((q + 1) / 2 == k);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(q + 1, 2);
        assert(q + 1 == 2 * ((q + 1) / 2) + ((q + 1) % 2));
        assert((q + 1) % 2 == 1);
        assert(((q % 2) == 0) != (((q + 1) % 2) == 0));
    } else {
        assert(r == 1);
        assert(q + 1 == 2 * (k + 1));
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_div(
            q + 1, 2, k + 1, 0
        );
        assert((q + 1) / 2 == k + 1);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(q + 1, 2);
        assert(q + 1 == 2 * ((q + 1) / 2) + ((q + 1) % 2));
        assert((q + 1) % 2 == 0);
        assert(((q % 2) == 0) != (((q + 1) % 2) == 0));
    }
}

proof fn lemma_div_add_buffer(i: int, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        (i + (buffer_size as int)) / (buffer_size as int)
            == i / (buffer_size as int) + 1,
{
    godel_subgoal_1(i, buffer_size);
}

proof fn lemma_mod2_zero_flips(q: int)
    ensures
        ((q % 2) == 0) != (((q + 1) % 2) == 0),
{
    godel_subgoal_2(q);
}

pub proof fn log_entry_alive_value_wrap_around(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{
    let b: int = buffer_size as int;
    lemma_div_add_buffer(i, buffer_size);
    let q: int = i / b;
    lemma_mod2_zero_flips(q);
    assert((i + b) / b == q + 1);
    assert(log_entry_alive_value(i, buffer_size) == ((q % 2) == 0));
    assert(log_entry_alive_value(i + b, buffer_size) == (((q + 1) % 2) == 0));
    assert(log_entry_alive_value(i, buffer_size)
        != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
