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

proof fn godel_subgoal_2(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        (i + (buffer_size as int)) / (buffer_size as int) == i / (buffer_size as int) + 1,
{
    let b: int = buffer_size as int;
    assert(b > 0);
    assert(i == (i / b) * b + i % b) by (nonlinear_arith)
        requires b > 0;
    assert(0 <= i % b && i % b < b) by (nonlinear_arith)
        requires b > 0;
    assert(i + b == (i / b + 1) * b + i % b) by (nonlinear_arith)
        requires
            b > 0,
            i == (i / b) * b + i % b;
    assert((i + b) / b == i / b + 1) by (nonlinear_arith)
        requires
            b > 0,
            0 <= i % b && i % b < b,
            i + b == (i / b + 1) * b + i % b;
}

pub proof fn log_entry_alive_value_wrap_around(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{

    let b: int = buffer_size as int;
    godel_subgoal_2(i, buffer_size);
    assert((i + b) / b == i / b + 1);
    godel_subgoal_1(i / b);
    assert(log_entry_alive_value(i, buffer_size) == (((i / b) % 2) == 0));
    assert(log_entry_alive_value(i + b, buffer_size) == ((((i + b) / b) % 2) == 0));
    assert(log_entry_alive_value(i + b, buffer_size) == ((((i / b + 1) % 2) == 0)));
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + b, buffer_size));

}


}
