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
        (i + b as int) / (b as int) == i / (b as int) + 1,
{
    let bi: int = b as int;
    let q: int = i / bi;
    let r: int = i % bi;
    assert(bi > 0);
    assert(i == bi * q + r) by {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(i, bi, q, r);
    }
    assert(0 <= r && r < bi) by {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(i, bi, q, r);
    }
    assert((q + 1) * bi == bi * q + bi) by (nonlinear_arith);
    assert(i + bi == (q + 1) * bi + r) by {
        assert(i + bi == (bi * q + r) + bi);
        assert((bi * q + r) + bi == bi * q + bi + r);
        assert(bi * q + bi + r == (q + 1) * bi + r);
    }
    assert((i + bi) / bi == q + 1) by {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_div(i + bi, bi, q + 1, r);
    }
}

proof fn godel_subgoal_1(q: int)
    ensures
        (q % 2 == 0) != ((q + 1) % 2 == 0),
{
    let r: int = q % 2;
    assert(0 <= r && r < 2) by {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(q, 2, q / 2, r);
    }
    assert(r == 0 || r == 1);

    if r == 0 {
        let k: int = q / 2;
        assert(q == 2 * k + 0);
        assert(q + 1 == 2 * k + 1);

        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(q + 1, 2);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_div(q + 1, 2, k, 1);
        assert((q + 1) % 2 == 1);
    } else {
        let k: int = q / 2;
        assert(q == 2 * k + 1);
        assert(q + 1 == 2 * (k + 1) + 0);

        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(q + 1, 2);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_div(q + 1, 2, k + 1, 0);
        assert((q + 1) % 2 == 0);
    }
}

proof fn godel_subgoal_2(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        ((i / (buffer_size as int)) % 2 == 0) != (((i + (buffer_size as int)) / (buffer_size as int)) % 2 == 0),
{
    godel_subgoal_0(i, buffer_size);
    assert((i + (buffer_size as int)) / (buffer_size as int) == i / (buffer_size as int) + 1);
    godel_subgoal_1(i / (buffer_size as int));
}

proof fn godel_subgoal_3(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{
    godel_subgoal_2(i, buffer_size);
}

proof fn godel_subgoal_0(i: int, b: nat)
    requires
        b > 0,
    ensures
        (i + b as int) / (b as int) == i / (b as int) + 1,
{
    let bi: int = b as int;
    let q: int = i / bi;
    let r: int = i % bi;
    assert(bi > 0);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(i, bi);
    assert(i == bi * q + r);
    assert(0 <= r && r < bi);
    assert((q + 1) * bi == bi * q + bi) by (nonlinear_arith);
    assert(i + bi == (q + 1) * bi + r) by {
        assert(i + bi == (bi * q + r) + bi);
        assert((bi * q + r) + bi == bi * q + bi + r);
        assert(bi * q + bi + r == (q + 1) * bi + r);
    }
    assert((i + bi) / bi == q + 1) by {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_div(i + bi, bi, q + 1, r);
    }
}

proof fn godel_subgoal_1(q: int)
    ensures
        (q % 2 == 0) != ((q + 1) % 2 == 0),
{
    let r: int = q % 2;
    assert(0 <= r && r < 2);
    assert(r == 0 || r == 1);

    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(q, 2);
    let k: int = q / 2;
    assert(q == 2 * k + r);

    if r == 0 {
        assert(q == 2 * k + 0);
        assert(q + 1 == 2 * k + 1);
        assert(q + 1 == k * 2 + 1);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_mod(q + 1, 2, k, 1);
        assert((q + 1) % 2 == 1);
    } else {
        assert(r == 1);
        assert(q == 2 * k + 1);
        assert(q + 1 == 2 * (k + 1) + 0);
        assert(q + 1 == (k + 1) * 2 + 0);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_mod(q + 1, 2, k + 1, 0);
        assert((q + 1) % 2 == 0);
    }
}

proof fn godel_subgoal_2(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        ((i / (buffer_size as int)) % 2 == 0) != (((i + (buffer_size as int)) / (buffer_size as int)) % 2 == 0),
{
    godel_subgoal_0(i, buffer_size);
    assert((i + (buffer_size as int)) / (buffer_size as int) == i / (buffer_size as int) + 1);
    godel_subgoal_1(i / (buffer_size as int));
}

proof fn godel_subgoal_3(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{
    godel_subgoal_2(i, buffer_size);
}

pub proof fn log_entry_alive_value_wrap_around(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{
    godel_subgoal_3(i, buffer_size);
}


}
