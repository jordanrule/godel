use vstd::bytes::*;
use vstd::prelude::*;
fn main() {}
verus! {

pub trait Marshalable: Sized {
    spec fn is_marshalable(&self) -> bool;

    #[verifier::external_body]
    spec fn ghost_serialize(&self) -> Seq<u8>
        recommends
            self.is_marshalable(),
    {
        unimplemented!()
    }

    spec fn view_equal(&self, other: &Self) -> bool;

    #[verifier::external_body]
    proof fn lemma_view_equal_symmetric(&self, other: &Self)
        ensures
            self.view_equal(other) == other.view_equal(self),
    {
        unimplemented!()
    }

    #[verifier::external_body]
    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self)
        requires
            !self.view_equal(other),
            self.ghost_serialize().len() <= other.ghost_serialize().len(),
        ensures
            self.ghost_serialize() != other.ghost_serialize().subrange(
                0,
                self.ghost_serialize().len() as int,
            ),
    {
        unimplemented!()
    }

    #[verifier::external_body]
    proof fn lemma_same_views_serialize_the_same(&self, other: &Self)
        requires
            self.view_equal(other),
        ensures
            self.is_marshalable() == other.is_marshalable(),
            self.ghost_serialize() == other.ghost_serialize(),
    {
        unimplemented!()
    }
}

impl Marshalable for u64 {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self@ === other@
    }

    #[verifier::external_body]
    proof fn lemma_view_equal_symmetric(&self, other: &Self) {
        unimplemented!()
    }

    open spec fn is_marshalable(&self) -> bool {
        true
    }

    open spec fn ghost_serialize(&self) -> Seq<u8> {
        spec_u64_to_le_bytes(*self)
    }

    #[verifier::external_body]
    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
        unimplemented!()
    }

    #[verifier::external_body]
    proof fn lemma_same_views_serialize_the_same(self: &Self, other: &Self) {
        unimplemented!()
    }
}

impl Marshalable for usize {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self@ === other@
    }

    #[verifier::external_body]
    proof fn lemma_view_equal_symmetric(&self, other: &Self) {
        unimplemented!()
    }

    open spec fn is_marshalable(&self) -> bool {
        &&& *self as int <= u64::MAX
    }

    open spec fn ghost_serialize(&self) -> Seq<u8> {
        (*self as u64).ghost_serialize()
    }

    #[verifier::external_body]
    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
        unimplemented!()
    }

    #[verifier::external_body]
    proof fn lemma_same_views_serialize_the_same(self: &Self, other: &Self) {
        unimplemented!()
    }
}

proof fn godel_subgoal_1(
    s: Seq<u8>,
    t: Seq<u8>,
    u: Seq<u8>,
    v: Seq<u8>,
    k: int,
)
    requires
        0 <= k,
        k <= s.len(),
        k <= t.len(),
        s.subrange(0, k) != t.subrange(0, k),
        s.len() + u.len() <= t.len() + v.len(),
    ensures
        s + u != (t + v).subrange(0, s.len() + u.len()),
{
    if !(exists|i: int| 0 <= i < k && s[i] != t[i]) {
        assert(s.subrange(0, k).len() == k);
        assert(t.subrange(0, k).len() == k);
        assert forall|i: int| 0 <= i < s.subrange(0, k).len() implies
            s.subrange(0, k)[i] == t.subrange(0, k)[i]
        by {
            assert(0 <= i < k);
            assert(s.subrange(0, k)[i] == s[i]);
            assert(t.subrange(0, k)[i] == t[i]);
        };
        assert(s.subrange(0, k).len() == t.subrange(0, k).len());
        assert(s.subrange(0, k) =~= t.subrange(0, k));
    }

    assert(exists|i: int| 0 <= i < k && s[i] != t[i]);
    let i = choose|i: int| 0 <= i < k && s[i] != t[i];
    assert(0 <= i < k);
    assert(i < s.len());
    assert(i < t.len());
    assert(i < s.len() + u.len());
    assert((s + u).len() == s.len() + u.len());
    assert((t + v).len() == t.len() + v.len());
    assert(s.len() + u.len() <= (t + v).len());
    assert((t + v).subrange(0, s.len() + u.len()).len() == s.len() + u.len());
    assert((s + u)[i] == s[i]);
    assert((t + v)[i] == t[i]);
    assert((t + v).subrange(0, s.len() + u.len())[i] == (t + v)[i]);
    assert((s + u)[i] != (t + v).subrange(0, s.len() + u.len())[i]);
    assert(s + u != (t + v).subrange(0, s.len() + u.len()));
}

impl<T: Marshalable, U: Marshalable> Marshalable for (T, U) {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self.0.view_equal(&other.0) && self.1.view_equal(&other.1)
    }

    #[verifier::external_body]
    proof fn lemma_view_equal_symmetric(&self, other: &Self) {
        unimplemented!()
    }

    open spec fn is_marshalable(&self) -> bool {
        &&& self.0.is_marshalable()
        &&& self.1.is_marshalable()
        &&& self.0.ghost_serialize().len() + self.1.ghost_serialize().len() <= usize::MAX
    }

    open spec fn ghost_serialize(&self) -> Seq<u8> {
        self.0.ghost_serialize() + self.1.ghost_serialize()
    }

    #[verifier::external_body]
    proof fn lemma_same_views_serialize_the_same(self: &Self, other: &Self) {
        unimplemented!()
    }

    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
    }
}

} // verus!
