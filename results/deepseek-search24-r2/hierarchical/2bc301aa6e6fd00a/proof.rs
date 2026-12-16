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
    assert(d > 0);

    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(i, d);
    assert(i == d * (i / d) + (i % d));
    assert(0 <= i % d && i % d < d);

    let q: int = i / d;
    let r: int = i % d;
    assert(i == d * q + r);

    assert(d * q == q * d) by (nonlinear_arith);
    assert((q + 1) * d == q * d + d) by (nonlinear_arith);

    assert(i + d == q * d + r + d);
    assert(q * d + r + d == q * d + d + r);
    assert(i + d == (q + 1) * d + r);

    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_div(
        i + d,
        d,
        q + 1,
        r,
    );
    assert((i + d) / d == q + 1);
}

proof fn godel_subgoal_1(q: int)
    ensures
        ((q % 2) == 0) != (((q + 1) % 2) == 0),
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(q, 2);
    assert(0 <= q % 2 && q % 2 < 2);

    if q % 2 == 0 {
        assert(q + 1 == 2 * (q / 2) + 1);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_div(
            q + 1,
            2,
            q / 2,
            1,
        );
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(q + 1, 2);
        assert((q + 1) % 2 == 1);
    } else {
        assert(q % 2 == 1);
        assert(q + 1 == 2 * (q / 2 + 1) + 0);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_div(
            q + 1,
            2,
            q / 2 + 1,
            0,
        );
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(q + 1, 2);
        assert((q + 1) % 2 == 0);
    }
}

pub proof fn log_entry_alive_value_wrap_around(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{

    godel_subgoal_0(i, buffer_size);
    let q: int = i / (buffer_size as int);
    godel_subgoal_1(q);
    assert((i + (buffer_size as int)) / (buffer_size as int) == q + 1);
    assert(log_entry_alive_value(i, buffer_size) == ((q % 2) == 0));
    assert(log_entry_alive_value(i + (buffer_size as int), buffer_size) == (((q + 1) % 2) == 0));
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));

}


}
