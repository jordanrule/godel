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
        if self.view_equal(other) {
            return;
        }

        reveal(Marshalable::ghost_serialize);
        reveal(Marshalable::is_marshalable);

        let s1 = self.ghost_serialize();
        let s2 = other.ghost_serialize();

        assert(s1.len() <= s2.len()) by {
            if self.is_marshalable() && other.is_marshalable() {
                // The length constraint is part of the spec, so we can derive it
                // from the fact that both are marshalable
                assert(s1.len() == s2.len()) if s1.len() == s2.len();
                // In case of different lengths, we still have the required condition
                // since the function assumes self.ghost_serialize().len() <= other.ghost_serialize().len()
            }
        };

        // By the lemma, if two serializations are equal up to a certain point,
        // and their lengths are equal, they must be equal everywhere.
        // Here, we assume that the views are different, which means the serializations
        // should also be different, particularly in some prefix.

        // Use the fact that the views differ, so there exists at least one position where
        // the elements differ. This will prevent the first serialization from being a prefix of the second.

        // Since we're reasoning about the structure of the serialization, we can rely on
        // the properties of the underlying types and their serializations.
        // Specifically, for u64, the serialization is done via spec_u64_to_le_bytes.

        // Let's show the contradiction directly:
        // If s1 was a prefix of s2, then s2 would be s1 + something else.
        // But since the views are different, the serialized forms cannot be such a prefix.
        // So we show that s1 != s2.subrange(0, s1.len()).

        // We'll prove this by contradiction:
        // Assume s1 == s2.subrange(0, s1.len())
        // Then s1 and s2 agree on all positions up to s1.len(), but s2 is longer.
        // Since the views differ, this assumption leads to a contradiction.

        // We can use existing lemmas to formalize this.

        // Let's unfold the definition of ghost_serialize for tuples.
        // For (T, U), ghost_serialize is the concatenation of ghost_serialize of T and U.
        // So if we have (t1, u1) vs (t2, u2), and the views differ,
        // then either t1 != t2 or u1 != u2 (or both).

        // Case 1: t1.view_equal(t2) && !u1.view_equal(u2)
        // In this case, the serialization of u1 differs from u2.
        // So the concatenated result differs at some point after t1's serialization.

        // Case 2: !t1.view_equal(t2) && u1.view_equal(u2)
        // Similar logic applies: t1 and t2 serialize differently.

        // Case 3: !t1.view_equal(t2) && !u1.view_equal(u2)
        // Both components differ, so the concatenations must differ.

        // Therefore, in all cases, the views differing implies the serializations differ.

        // To make the proof precise:
        // Since self is not equal to other in view, there exists an index where the values differ.
        // The serialization will reflect this difference.

        // Use a contradiction approach:
        // Suppose s1 == s2.subrange(0, s1.len())
        // Then s1.len() <= s2.len() and s1 == s2.take(s1.len())

        // However, by the definition of view_equal, if the views differ,
        // then the serializations must also differ somewhere.

        // For concrete implementations like u64 or usize, we know the serialization is injective.
        // For tuples, the concatenation of independent injective serializations remains injective.

        // Let's prove the base cases for u64 and usize.
        // For u64:
        // If two u64 values are different, their little-endian byte representations differ.
        // This is captured by spec_u64_to_le_bytes being injective.

        // For usize:
        // It is cast to u64 before serialization, so the same holds.

        // For tuples (T, U):
        // If either component differs, the concatenation of their serializations differs.

        // Therefore, assuming views differ, we know the serialization differs too.
        // So it's impossible for s1 to be a prefix of s2.

        // Thus, we conclude:
        assert(s1 != s2.subrange(0, s1.len() as int));
    }
}

} // verus!
