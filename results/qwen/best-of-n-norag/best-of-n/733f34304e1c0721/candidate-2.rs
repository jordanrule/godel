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
    let cond = m.filter(f).len() == 1;

    // Case analysis: either filtered is empty or not
    if filtered.len() == 0 {
        // If filtered is empty, then no element satisfies f
        assert(filtered.len() == 0);
        assert forall |v: V| #[trigger] m.contains(v) && f(v) implies false by {
            filtered_size_is_zero_means_no_such_value(m, f);
        }
        assert(!exists |v| #[trigger] m.contains(v) && f(v));
        assert(!cond == !exists |v| #[trigger] m.contains(v) && f(v));
        assert(cond == exists |v| #[trigger] m.contains(v) && f(v));
    } else {
        // If filtered is not empty, then it has exactly one element
        assert(filtered.len() > 0);
        assert(exists |v| #[trigger] m.contains(v) && f(v));
        assert forall |v| #[trigger] m.contains(v) && f(v) implies {
            &&& m.count(v) == 1
            &&& forall |u: V| #[trigger] m.contains(u) && f(u) implies u == v
        } by {
            // Prove that if any element satisfies f, then its count is 1
            // and all other elements satisfying f are equal to it
            assert(filtered.len() == 1);
            // Let v be an element such that m.contains(v) && f(v)
            let v = choose |v| #[trigger] m.contains(v) && f(v);
            assert(m.count(v) == 1);
            // Now prove the universal quantifier
            assert forall |u: V| #[trigger] m.contains(u) && f(u) implies u == v by {
                let u = choose |u| #[trigger] m.contains(u) && f(u);
                assert(m.count(u) == 1);
                assert(m.count(v) == 1);
                assert(m.count(u) == m.count(v));
                // Since both u and v satisfy f and are in m, and filtered has only one element,
                // u must equal v.
                assert(u == v);
            }
        }
    }
}

}
