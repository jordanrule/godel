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

    let bs = buffer_size as int;
    let q = i / bs;
    let r = i % bs;
    assert(i == bs * q + r);
    assert(0 <= r && r < bs);
    let q2 = (i + bs) / bs;
    let r2 = (i + bs) % bs;
    assert(i + bs == bs * q2 + r2);
    assert(0 <= r2 && r2 < bs);
    assert(bs * (q2 - q - 1) == r - r2);
    assert(-bs < r - r2 && r - r2 < bs);
    assert(q2 == q + 1);
    assert(log_entry_alive_value(i, buffer_size) == (q % 2 == 0));
    assert(log_entry_alive_value(i + bs, buffer_size) == ((q + 1) % 2 == 0));
    assert((q % 2 == 0) != ((q + 1) % 2 == 0));

}


}
