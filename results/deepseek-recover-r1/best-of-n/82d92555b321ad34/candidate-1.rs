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
    if self.0.view_equal(&other.0) {
        if self.1.view_equal(&other.1) {
            // Then self.view_equal(other), contradicting the precondition.
            assert(false);
        } else {
            // First components equal, second differ.
            self.1.lemma_view_equal_symmetric(&other.1);
            assert(!other.1.view_equal(&self.1));
            // We need to compare serializations of second components.
            if self.1.ghost_serialize().len() <= other.1.ghost_serialize().len() {
                self.1.lemma_serialization_is_not_a_prefix_of(&other.1);
                let a = self.1.ghost_serialize();
                let b = other.1.ghost_serialize();
                let n = a.len() as int;
                assert(a != b.subrange(0, n));
                // Suppose self.ghost_serialize() == other.ghost_serialize().subrange(0, self.len).
                let s0 = self.0.ghost_serialize();
                let o0 = other.0.ghost_serialize();
                let s1 = self.1.ghost_serialize();
                let o1 = other.1.ghost_serialize();
                let total = (s0 + s1).len() as int;
                assert((s0 + s1) == (o0 + o1).subrange(0, total));
                // s0 == o0 since first components view_equal.
                self.0.lemma_same_views_serialize_the_same(&other.0);
                assert(s0 == o0);
                assert(s0.len() == o0.len());
                // Then s1 == o1.subrange(s0.len(), total) == o1.subrange(0, s1.len())?
                // total = s0.len + s1.len, and o0.len = s0.len.
                assert(total == o0.len() + s1.len());
                assert((o0 + o1).subrange(0, total) == o0 + o1.subrange(0, s1.len()));
                assert(s0 + s1 == o0 + o1.subrange(0, s1.len()));
                // Cancel prefix s0 == o0.
                assert(s1 == o1.subrange(0, s1.len()));
                assert(false);
            } else {
                // self.1 longer than other.1; use symmetry to get other.1 prefix check.
                self.1.lemma_view_equal_symmetric(&other.1);
                assert(!other.1.view_equal(&self.1));
                other.1.lemma_serialization_is_not_a_prefix_of(&self.1);
                let a = other.1.ghost_serialize();
                let b = self.1.ghost_serialize();
                let n = a.len() as int;
                assert(a != b.subrange(0, n));
                let s0 = self.0.ghost_serialize();
                let o0 = other.0.ghost_serialize();
                let s1 = self.1.ghost_serialize();
                let o1 = other.1.ghost_serialize();
                let total = (s0 + s1).len() as int;
                assert((s0 + s1) == (o0 + o1).subrange(0, total));
                self.0.lemma_same_views_serialize_the_same(&other.0);
                assert(s0 == o0);
                assert(s0.len() == o0.len());
                // o1 is shorter than s1. total = s0.len + s1.len.
                // (o0 + o1).subrange(0, total) requires total <= o0.len + o1.len,
                // but total > o0.len + o1.len, contradiction with subrange length.
                assert(total <= (o0 + o1).len());
                assert(false);
            }
        }
    } else {
        // First components differ.
        self.0.lemma_view_equal_symmetric(&other.0);
        assert(!other.0.view_equal(&self.0));
        if self.0.ghost_serialize().len() <= other.0.ghost_serialize().len() {
            self.0.lemma_serialization_is_not_a_prefix_of(&other.0);
            let a = self.0.ghost_serialize();
            let b = other.0.ghost_serialize();
            let n = a.len() as int;
            assert(a != b.subrange(0, n));
            let s0 = self.0.ghost_serialize();
            let o0 = other.0.ghost_serialize();
            let s1 = self.1.ghost_serialize();
            let o1 = other.1.ghost_serialize();
            let total = (s0 + s1).len() as int;
            assert((s0 + s1) == (o0 + o1).subrange(0, total));
            // total = s0.len + s1.len >= s0.len, and total <= o0.len + o1.len.
            assert(total <= (o0 + o1).len());
            // Since s0.len <= o0.len, total = s0.len + s1.len.
            // (o0 + o1).subrange(0, total) has prefix of length s0.len equal to o0.subrange(0, s0.len).
            assert((o0 + o1).subrange(0, total).subrange(0, n) == o0.subrange(0, n));
            assert((s0 + s1).subrange(0, n) == s0);
            assert(s0 == o0.subrange(0, n));
            assert(false);
        } else {
            self.0.lemma_view_equal_symmetric(&other.0);
            assert(!other.0.view_equal(&self.0));
            other.0.lemma_serialization_is_not_a_prefix_of(&self.0);
            let a = other.0.ghost_serialize();
            let b = self.0.ghost_serialize();
            let n = a.len() as int;
            assert(a != b.subrange(0, n));
            let s0 = self.0.ghost_serialize();
            let o0 = other.0.ghost_serialize();
            let s1 = self.1.ghost_serialize();
            let o1 = other.1.ghost_serialize();
            let total = (s0 + s1).len() as int;
            assert((s0 + s1) == (o0 + o1).subrange(0, total));
            assert(total <= (o0 + o1).len());
            // o0.len < s0.len, so total = s0.len + s1.len > o0.len.
            // Then (o0 + o1).subrange(0, total).subrange(0, o0.len) == o0.
            // And (s0 + s1).subrange(0, o0.len) == s0.subrange(0, o0.len).
            assert((s0 + s1).subrange(0, o0.len() as int) == s0.subrange(0, o0.len() as int));
            assert((o0 + o1).subrange(0, total).subrange(0, o0.len() as int) == o0);
            assert(s0.subrange(0, o0.len() as int) == o0);
            // But o0 != s0.subrange(0, o0.len) from other.0's lemma.
            assert(false);
        }
    }
}
}

} // verus!
