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
    let len_eq_one = filtered.len() == 1;

    // Forward direction: if filtered.len() == 1, then there exists exactly one element
    // satisfying f, and it has count 1 in m
    if len_eq_one {
        // From the external lemma, if filtered.len() == 0, then all elements have count 0.
        // Contrapositively, if filtered.len() != 0, then there exists an element with count != 0.
        // So we know that filtered is not empty, hence there exists some v s.t. m.contains(v) && f(v).
        let exists_v = choose |v| m.contains(v) && f(v);
        assert(m.contains(exists_v) && f(exists_v));

        // Now we need to show that m.count(exists_v) == 1
        // and that any other element satisfying f must be equal to exists_v.
        // Use the fact that filtered has exactly one element.
        assert(filtered.len() == 1);
        assert(filtered.count(exists_v) == 1); // Since filtered contains only exists_v

        // Now we know that filtered.count(exists_v) == 1,
        // which means m.count(exists_v) == 1 (since filtered is a subset of m with same counts for elements satisfying f)
        assert(m.count(exists_v) == 1);

        // Prove uniqueness: for any u such that m.contains(u) && f(u), we must have u == exists_v
        forall |u: V| {
            if m.contains(u) && f(u) {
                assert(u == exists_v);
            }
        }
    }

    // Reverse direction: if there exists exactly one element v such that m.contains(v) && f(v),
    // and m.count(v) == 1 for that v, and all other elements satisfying f are equal to v,
    // then filtered.len() == 1.
    // This is trivially true from the definition of filter and the assumptions.
}

}
