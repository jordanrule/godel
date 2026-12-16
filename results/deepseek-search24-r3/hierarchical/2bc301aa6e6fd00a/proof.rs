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
        (i + buffer_size as int) / (buffer_size as int) == i / (buffer_size as int) + 1,
{
    let b: int = buffer_size as int;
    let q: int = i / b;
    let r: int = i % b;
    assert(b > 0);
    assert(0 <= r && r < b);
    assert(i == b * q + r) by (nonlinear_arith)
        requires
            b > 0,
            q == i / b,
            r == i % b,
            0 <= r && r < b,
    ;
    assert(i + b == b * (q + 1) + r) by (nonlinear_arith)
        requires
            i == b * q + r,
    ;
    assert((b * (q + 1) + r) / b == q + 1) by (nonlinear_arith)
        requires
            b > 0,
            0 <= r && r < b,
    ;
    assert((i + b) / b == q + 1);
}

proof fn godel_subgoal_2(q: int)
    ensures
        (q % 2 == 0) != ((q + 1) % 2 == 0),
{
    assert(0 <= q % 2 && q % 2 < 2);
    assert(q == 2 * (q / 2) + q % 2) by (nonlinear_arith)
        requires
            2 > 0,
            0 <= q % 2 && q % 2 < 2,
    ;
    if q % 2 == 0 {
        assert(q == 2 * (q / 2));
        assert(q + 1 == 2 * (q / 2) + 1);
        assert((q + 1) % 2 == 1) by (nonlinear_arith)
            requires
                2 > 0,
                q + 1 == 2 * (q / 2) + 1,
                0 <= 1 && 1 < 2,
        ;
        assert((q % 2 == 0) != ((q + 1) % 2 == 0));
    } else {
        assert(q % 2 == 1);
        assert(q == 2 * (q / 2) + 1);
        assert(q + 1 == 2 * ((q / 2) + 1) + 0);
        assert((q + 1) % 2 == 0) by (nonlinear_arith)
            requires
                2 > 0,
                q + 1 == 2 * ((q / 2) + 1) + 0,
                0 <= 0 && 0 < 2,
        ;
        assert((q % 2 == 0) != ((q + 1) % 2 == 0));
    }
}

proof fn lemma_div_add_self_euclid(i: int, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        (i + buffer_size as int) / (buffer_size as int) == i / (buffer_size as int) + 1,
{
    godel_subgoal_1(i, buffer_size);
}

proof fn lemma_mod2_zero_flip(q: int)
    ensures
        (q % 2 == 0) != ((q + 1) % 2 == 0),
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
    let q: int = i / b;
    lemma_div_add_self_euclid(i, buffer_size);
    lemma_mod2_zero_flip(q);
    assert((i + buffer_size as int) / b == q + 1);
    assert((q % 2 == 0) != ((q + 1) % 2 == 0));
    assert(log_entry_alive_value(i, buffer_size) == ((q % 2) == 0));
    assert(log_entry_alive_value(i + (buffer_size as int), buffer_size) == (((q + 1) % 2) == 0));
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
