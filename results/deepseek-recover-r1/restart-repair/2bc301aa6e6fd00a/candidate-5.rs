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

pub proof fn log_entry_alive_value_wrap_around(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{
    let b: int = buffer_size as int;
    let q: int = i / b;
    assert(i == b * q + i % b) by(nonlinear_arith)
        requires
            b > 0,
            q == i / b,
    ;
    assert(i + b == b * (q + 1) + i % b) by(nonlinear_arith)
        requires
            b > 0,
            q == i / b,
            i == b * q + i % b,
    ;
    assert((i + b) / b == q + 1) by(nonlinear_arith)
        requires
            b > 0,
            q == i / b,
            i == b * q + i % b,
            i + b == b * (q + 1) + i % b,
            0 <= i % b < b,
    ;
    assert(log_entry_alive_value(i, buffer_size) == ((q % 2) == 0));
    assert(log_entry_alive_value(i + (buffer_size as int), buffer_size) == (((q + 1) % 2) == 0));
    assert((q % 2) != ((q + 1) % 2)) by(nonlinear_arith)
        requires
            q == i / b,
    ;
}


}
