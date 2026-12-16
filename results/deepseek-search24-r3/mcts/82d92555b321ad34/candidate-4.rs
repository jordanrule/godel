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
        let a = self.0.ghost_serialize();
        let b = self.1.ghost_serialize();
        let c = other.0.ghost_serialize();
        let d = other.1.ghost_serialize();
        let self_seq = self.ghost_serialize();
        let other_seq = other.ghost_serialize();
        let n = self_seq.len() as int;
        assert(self_seq == a + b);
        assert(other_seq == c + d);
        assert(n == a.len() + b.len());
        assert(n <= other_seq.len());

        if self_seq == other_seq.subrange(0, n) {
            // First component occupies initial segment.
            assert(a.len() <= n);
            assert(a == self_seq.subrange(0, a.len() as int));
            assert(self_seq.subrange(0, a.len() as int) == other_seq.subrange(0, a.len() as int));
            assert(a == other_seq.subrange(0, a.len() as int));
            // other_seq.subrange(0, a.len()) == c.subrange(0, a.len()) when a.len() <= c.len()
            if a.len() <= c.len() {
                assert(other_seq.subrange(0, a.len() as int) == c.subrange(0, a.len() as int));
                assert(a == c.subrange(0, a.len() as int));
                // If a.len() < c.len(), then a is a proper prefix of c, contradicting
                // lemma_serialization_is_not_a_prefix_of for the first components.
                if a.len() < c.len() {
                    self.0.lemma_serialization_is_not_a_prefix_of(&other.0);
                    assert(false);
                }
                // So a.len() == c.len() and a == c.
                assert(a.len() == c.len());
                assert(a == c);
                // Then self.0.view_equal(&other.0) must hold? Not directly; but
                // we can use the prefix lemma: if !view_equal, then a != c.subrange(0, a.len()).
                // Since a == c.subrange(0, a.len()) and a.len() == c.len(), c.subrange(0,a.len())==c.
                // Thus if !view_equal, contradiction.
                if !self.0.view_equal(&other.0) {
                    self.0.lemma_serialization_is_not_a_prefix_of(&other.0);
                    assert(false);
                }
                // Now second component: b == other_seq.subrange(a.len(), n)
                assert(b == self_seq.subrange(a.len() as int, n));
                assert(self_seq.subrange(a.len() as int, n) == other_seq.subrange(a.len() as int, n));
                assert(other_seq.subrange(a.len() as int, n) == d.subrange(0, b.len() as int));
                assert(b == d.subrange(0, b.len() as int));
                if b.len() < d.len() {
                    self.1.lemma_serialization_is_not_a_prefix_of(&other.1);
                    assert(false);
                }
                assert(b.len() == d.len());
                assert(b == d);
                if !self.1.view_equal(&other.1) {
                    self.1.lemma_serialization_is_not_a_prefix_of(&other.1);
                    assert(false);
                }
                // Both view_equal, so self.view_equal(other), contradicting hypothesis.
                assert(self.view_equal(other));
                assert(false);
            } else {
                // a.len() > c.len(): then c is a proper prefix of a.
                // other_seq.subrange(0, a.len()) starts with c then d.
                // a == other_seq.subrange(0, a.len()) has c as prefix.
                assert(c == other_seq.subrange(0, c.len() as int));
                assert(c == a.subrange(0, c.len() as int));
                // c is a proper prefix of a, contradicting lemma for other.0 vs self.0
                // (with roles swapped). Use symmetry of view_equal.
                self.0.lemma_view_equal_symmetric(&other.0);
                if !other.0.view_equal(&self.0) {
                    other.0.lemma_serialization_is_not_a_prefix_of(&self.0);
                    assert(false);
                }
                assert(other.0.view_equal(&self.0));
                assert(self.0.view_equal(&other.0));
                // Now c.len() < a.len(), and c == a.subrange(0, c.len()).
                // But view_equal implies same serialization.
                self.0.lemma_same_views_serialize_the_same(&other.0);
                assert(a == c);
                assert(a.len() == c.len());
                assert(false);
            }
        }
    }
}

} // verus!
