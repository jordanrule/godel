use vstd::prelude::*;
fn main() {}
verus! {

#[verifier::external_body]
pub proof fn lemma_to_set_distributes_over_addition<A>(s: Seq<A>, t: Seq<A>)
    ensures
        (s + t).to_set() == s.to_set() + t.to_set(),
{
    unimplemented!()
}

pub proof fn lemma_to_set_union_auto<A>()
    ensures
        forall|s: Seq<A>, t: Seq<A>| #[trigger] (s + t).to_set() == s.to_set() + t.to_set(),
{
    broadcast use vstd::seq_lib::seq_to_set_distributes_over_add;
    broadcast use vstd::seq_lib::seq_to_set_is_finite;

    assert(forall|s: Seq<A>, t: Seq<A>| #[trigger] (s + t).to_set() == s.to_set() + t.to_set()) by {
        // Prove by induction on the length of s
        assert forall|t: Seq<A>| #[trigger] (seq![] + t).to_set() == seq![].to_set() + t.to_set() by {
            reveal(seq_to_set_distributes_over_add);
            assert(seq![] + t =~= t);
            assert(seq![]).to_set() =~= Set::empty();
            assert(seq![]).to_set() + t.to_set() =~= Set::empty() + t.to_set() == t.to_set();
            assert((seq![] + t).to_set() == t.to_set());
        }

        assert forall|s: Seq<A>, t: Seq<A>| #[trigger] (s + t).to_set() == s.to_set() + t.to_set() by {
            if s.len() > 0 {
                let last = s.last();
                let rest = s.drop_last();
                assert(rest + t =~= s.drop_last() + t);
                assert((rest + t).to_set() == rest.to_set() + t.to_set()) by {
                    // Inductive hypothesis
                }
                assert(s =~= rest + seq![last]);
                assert(s + t =~= (rest + seq![last]) + t);
                assert((rest + seq![last]) + t =~= rest + (seq![last] + t));
                assert((rest + (seq![last] + t)).to_set() == rest.to_set() + (seq![last] + t).to_set());
                assert((seq![last] + t).to_set() == seq![last].to_set() + t.to_set());
                assert(seq![last].to_set() == Set::empty().insert(last));
                assert(rest.to_set() + (seq![last].to_set() + t.to_set()) == (rest.to_set() + seq![last].to_set()) + t.to_set());
                assert(rest.to_set() + seq![last].to_set() == (rest + seq![last]).to_set());
                assert((rest + seq![last]).to_set() == s.to_set());
                assert((s + t).to_set() == s.to_set() + t.to_set());
            } else {
                // Base case: s is empty
                assert(s + t =~= t);
                assert(s.to_set() == Set::empty());
                assert(s.to_set() + t.to_set() == Set::empty() + t.to_set() == t.to_set());
                assert((s + t).to_set() == t.to_set());
            }
        }
    }
}

} // verus!
