use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

#[verifier::external_body]
pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{unimplemented!()}


#[verifier::external_body]
pub proof fn filtered_size_is_zero_means_no_such_value<V>(m: Multiset<V>, f: spec_fn(V) -> bool)
    ensures (m.filter(f).len() == 0) == (forall |v: V| !(#[trigger] m.contains(v) && f(v)))
{ unimplemented!()}


pub proof fn filtered_size_is_one_means_only_one_such_value<V>(m: Multiset<V>, f: spec_fn(V) -> bool)
    ensures
        (m.filter(f).len() == 1) == {
            &&& exists |v| #[trigger] m.contains(v) && f(v)
            &&& forall |v| #[trigger] m.contains(v) && f(v) ==> {
                &&& m.count(v) == 1
                &&& forall |u: V| #[trigger] m.contains(u) && f(u) ==> u == v
            }
        }
{
    let filtered = m.filter(f);
    assert(filtered.len() == 1 ==> exists |v| #[trigger] m.contains(v) && f(v));
    assert(exists |v| #[trigger] m.contains(v) && f(v) ==> filtered.len() == 1);

    if filtered.len() == 1 {
        // From the lemma that says if filter has length 1, then it contains exactly one element
        let v = choose |v| #[trigger] m.contains(v) && f(v);
        assert(m.contains(v) && f(v));
        assert(m.count(v) == 1);
        assert forall |u: V| #[trigger] m.contains(u) && f(u) implies u == v by {
            if m.contains(u) && f(u) {
                assert(m.filter(f).count(u) == 1);
                assert(m.filter(f).count(v) == 1);
                assert(m.filter(f).count(u) == m.filter(f).count(v));
                assert(u == v);
            }
        }
    } else {
        // If the filtered multiset is not of size 1, then the condition is false
        assert(!(exists |v| #[trigger] m.contains(v) && f(v)));
    }
}

}
