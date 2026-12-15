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

proof fn lemma_div_succ(x: int, b: int)
    requires
        b > 0,
    ensures
        (x + b) / b == x / b + 1,
{
    assert(x == b * (x / b) + x % b);
    assert(x % b < b);
    assert(x + b == b * (x / b + 1) + x % b);
}

proof fn lemma_parity_succ(n: int)
    ensures
        (n + 1) % 2 != n % 2,
{
    if n % 2 == 0 {
        assert((n + 1) % 2 == 1) by {
            assert(n + 1 == 2 * (n / 2) + 1);
        }
    } else {
        assert(n % 2 == 1);
        assert((n + 1) % 2 == 0) by {
            assert(n + 1 == 2 * ((n + 1) / 2)) by {
                assert(n + 1 == 2 * (n / 2) + 2);
                assert((n + 1) / 2 == n / 2 + 1) by {
                    assert(n == 2 * (n / 2) + 1);
                    assert(n + 1 == 2 * (n / 2 + 1) + 0);
                }
            }
        }
    }
}

pub proof fn log_entry_alive_value_wrap_around(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{
    lemma_div_succ(i, buffer_size as int);
    lemma_parity_succ(i / (buffer_size as int));
    assert(((i + buffer_size as int) / (buffer_size as int)) % 2 != (i / (buffer_size as int)) % 2);
}

}