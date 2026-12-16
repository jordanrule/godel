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

proof fn godel_subgoal_0(i: int, buffer_size: nat)
    requires buffer_size > 0
    ensures (i + (buffer_size as int)) / (buffer_size as int) == i / (buffer_size as int) + 1
{
    let b: int = buffer_size as int;
    assert(b > 0);
    assert(i == (i / b) * b + (i % b)) by(nonlinear_arith)
        requires b > 0;
    assert(0 <= i % b && i % b < b) by(nonlinear_arith)
        requires b > 0;
    assert(i + b == (i / b + 1) * b + (i % b)) by(nonlinear_arith)
        requires b > 0, i == (i / b) * b + (i % b);
    assert(i + b == ((i + b) / b) * b + ((i + b) % b)) by(nonlinear_arith)
        requires b > 0;
    assert(0 <= (i + b) % b && (i + b) % b < b) by(nonlinear_arith)
        requires b > 0;
    assert((i + b) / b == i / b + 1) by(nonlinear_arith)
        requires b > 0,
            i + b == ((i + b) / b) * b + ((i + b) % b),
            0 <= (i + b) % b && (i + b) % b < b,
            i + b == (i / b + 1) * b + (i % b),
            0 <= i % b && i % b < b;
}

proof fn godel_subgoal_1(q: int)
    ensures
        ((q % 2) == 0) != (((q + 1) % 2) == 0),
{
    assert(q == (q / 2) * 2 + (q % 2)) by(nonlinear_arith);
    assert(0 <= q % 2 && q % 2 < 2) by(nonlinear_arith);
    assert(q + 1 == ((q + 1) / 2) * 2 + ((q + 1) % 2)) by(nonlinear_arith);
    assert(0 <= (q + 1) % 2 && (q + 1) % 2 < 2) by(nonlinear_arith);

    if q % 2 == 0 {
        assert((q + 1) % 2 == 1) by(nonlinear_arith)
            requires
                q == (q / 2) * 2 + (q % 2),
                q % 2 == 0,
                q + 1 == ((q + 1) / 2) * 2 + ((q + 1) % 2),
                0 <= (q + 1) % 2 && (q + 1) % 2 < 2;
        assert(((q % 2) == 0) != (((q + 1) % 2) == 0));
    } else {
        assert(q % 2 == 1) by(nonlinear_arith)
            requires
                0 <= q % 2 && q % 2 < 2,
                q % 2 != 0;
        assert((q + 1) % 2 == 0) by(nonlinear_arith)
            requires
                q == (q / 2) * 2 + (q % 2),
                q % 2 == 1,
                q + 1 == ((q + 1) / 2) * 2 + ((q + 1) % 2),
                0 <= (q + 1) % 2 && (q + 1) % 2 < 2;
        assert(((q % 2) == 0) != (((q + 1) % 2) == 0));
    }
}

pub proof fn log_entry_alive_value_wrap_around(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{

    reveal(log_entry_alive_value);
    let b: int = buffer_size as int;
    let q: int = i / b;
    godel_subgoal_0(i, buffer_size);
    godel_subgoal_1(q);
    assert((i + (buffer_size as int)) / (buffer_size as int) == q + 1);
    assert(log_entry_alive_value(i, buffer_size) == ((q % 2) == 0));
    assert(log_entry_alive_value(i + (buffer_size as int), buffer_size) == (((q + 1) % 2) == 0));
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));

}


}
