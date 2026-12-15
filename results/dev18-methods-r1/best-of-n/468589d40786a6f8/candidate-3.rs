use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    let s = m.to_seq();
    reveal(m);
    assert(m.len() == s.len());
    assert(forall |v| m.count(v) == 0 <==> s.contains(v) == false);
    assert(forall |v| m.count(v) == 0 <==> s.to_multiset().count(v) == 0);
    assert(s.to_multiset().len() == s.len());
    assert(s.to_multiset().len() == m.len());
    assert(m.len() == 0 <==> s.to_multiset().len() == 0);
    assert(m.len() == 0 <==> forall |v| s.to_multiset().count(v) == 0);
    assert(m.len() == 0 <==> forall |v| m.count(v) == 0);
}

}