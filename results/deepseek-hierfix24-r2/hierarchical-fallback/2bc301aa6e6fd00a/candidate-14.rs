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
    let bi: int = b as int;
    let q: int = i / bi;
    let r: int = i % bi;

    assert(0 < bi);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(i, bi);
    assert(i == bi * q + r);
    assert(0 <= r < bi);

    assert((q + 1) * bi == bi * q + bi) by (nonlinear_arith);
    assert(i + bi == bi * q + r + bi);
    assert(bi * q + r + bi == (q + 1) * bi + r);
    assert(i + bi == (q + 1) * bi + r);

    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
        i + bi,
        bi,
        q + 1,
        r,
    );

    assert((i + bi) / bi == q + 1);
}

proof fn godel_subgoal_1(q: int)
    ensures
        ((q % 2) == 0) != (((q + 1) % 2) == 0),
{
    let r: int = q % 2;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(q, 2);
    assert(q == 2 * (q / 2) + r);
    assert(0 <= r < 2);

    if r == 0 {
        assert(q + 1 == 2 * (q / 2) + 1);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
            q + 1,
            2,
            q / 2,
            1,
        );
        assert((q + 1) % 2 == 1);
        assert(((q % 2) == 0) != (((q + 1) % 2) == 0));
    } else {
        assert(r == 1);
        assert(q + 1 == 2 * (q / 2 + 1) + 0);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
            q + 1,
            2,
            q / 2 + 1,
            0,
        );
        assert((q + 1) % 2 == 0);
        assert(((q % 2) == 0) != (((q + 1) % 2) == 0));
    }
}

pub proof fn log_entry_alive_value_wrap_around(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{

    let b: int = buffer_size as int;
    godel_subgoal_0(i, buffer_size);
    assert((i + b) / b == i / b + 1);

    godel_subgoal_1(i / b);
    assert(((i / b) % 2 == 0) != (((i / b + 1) % 2) == 0));

    assert(log_entry_alive_value(i, buffer_size) == (((i / b) % 2) == 0));
    assert(log_entry_alive_value(i + b, buffer_size) == ((((i + b) / b) % 2) == 0));
    assert(((((i + b) / b) % 2) == 0) <==> ((((i / b + 1) % 2) == 0)));
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + b, buffer_size));

}


}
