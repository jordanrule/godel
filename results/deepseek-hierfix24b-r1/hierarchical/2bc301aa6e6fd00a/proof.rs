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

proof fn godel_subgoal_1(i: int, b: nat)
    requires
        b > 0,
    ensures
        (i + b as int) / (b as int) == i / (b as int) + 1,
{
    let bi: int = b as int;
    assert(bi > 0);
    assert(0 <= i % bi);
    assert(i % bi < bi);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(i, bi);
    assert(i == bi * (i / bi) + i % bi);
    assert(bi * (i / bi) == (i / bi) * bi) by(nonlinear_arith);
    assert((i / bi + 1) * bi == (i / bi) * bi + bi) by(nonlinear_arith);
    assert(i + bi == (i / bi) * bi + bi + i % bi);
    assert(i + bi == (i / bi + 1) * bi + i % bi);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_div(
        i + bi, bi, i / bi + 1, i % bi
    );
}

proof fn godel_subgoal_2(q: int)
    ensures
        ((q % 2) == 0) != (((q + 1) % 2) == 0),
{
    let r: int = q % 2;
    assert(0 <= r);
    assert(r < 2);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(q, 2);
    assert(q == 2 * (q / 2) + r);
    if r == 0 {
        assert(q + 1 == 2 * (q / 2) + 1);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_div(
            q + 1, 2, q / 2, 1
        );
        assert((q + 1) % 2 == 1);
    } else {
        assert(r == 1);
        assert(q + 1 == 2 * (q / 2 + 1) + 0);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_div(
            q + 1, 2, q / 2 + 1, 0
        );
        assert((q + 1) % 2 == 0);
    }
}

pub proof fn log_entry_alive_value_wrap_around(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{

    let bi: int = buffer_size as int;
    godel_subgoal_1(i, buffer_size);
    assert((i + bi) / bi == i / bi + 1);
    godel_subgoal_2(i / bi);
    assert(((i / bi) % 2 == 0) != (((i / bi + 1) % 2) == 0));
    assert(log_entry_alive_value(i, buffer_size) == (((i / bi) % 2) == 0));
    assert(log_entry_alive_value(i + bi, buffer_size) == ((((i + bi) / bi) % 2) == 0));
    assert((((i + bi) / bi) % 2) == ((i / bi + 1) % 2));
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + bi, buffer_size));

}


}
