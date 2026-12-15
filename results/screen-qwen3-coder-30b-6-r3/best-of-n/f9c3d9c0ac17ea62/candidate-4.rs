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
    proof fn lemma_serialize_injective(&self, other: &Self)
        requires
            self.is_marshalable(),
            other.is_marshalable(),
            self.ghost_serialize() == other.ghost_serialize(),
        ensures
            self.view_equal(other),
    {
        unimplemented!()
    }
}

impl Marshalable for u64 {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self@ === other@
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
    proof fn lemma_serialize_injective(self: &Self, other: &Self) {
        unimplemented!()
    }
}

impl Marshalable for usize {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self@ === other@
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
    proof fn lemma_serialize_injective(self: &Self, other: &Self) {
        unimplemented!()
    }
}

impl<T: Marshalable, U: Marshalable> Marshalable for (T, U) {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self.0.view_equal(&other.0) && self.1.view_equal(&other.1)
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
    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
        unimplemented!()
    }

    proof fn lemma_serialize_injective(self: &Self, other: &Self) {
        reveal(Self::is_marshalable);
        reveal(Self::ghost_serialize);
        reveal(T::is_marshalable);
        reveal(U::is_marshalable);
        reveal(T::ghost_serialize);
        reveal(U::ghost_serialize);

        // First, we establish that the two serialized sequences are equal
        assert(self.0.ghost_serialize() + self.1.ghost_serialize() == other.0.ghost_serialize() + other.1.ghost_serialize());

        // Then we know the lengths match
        assert(self.0.ghost_serialize().len() + self.1.ghost_serialize().len() == other.0.ghost_serialize().len() + other.1.ghost_serialize().len());

        // Now we split the sequences into their components based on the length constraint.
        // Since both sides of the equality have the same total length, and they're concatenated sequences,
        // the first parts must match and the second parts must match too.
        let left_first = self.0.ghost_serialize();
        let left_second = self.1.ghost_serialize();
        let right_first = other.0.ghost_serialize();
        let right_second = other.1.ghost_serialize();

        // We know that left_first + left_second == right_first + right_second
        // and that len(left_first) + len(left_second) == len(right_first) + len(right_second)

        // From the definition of sequence concatenation and equality,
        // if A + B == C + D and len(A) + len(B) == len(C) + len(D),
        // then A == C and B == D
        assert(left_first == right_first);
        assert(left_second == right_second);

        // Apply the injectivity of the individual components
        self.0.lemma_serialize_injective(&other.0);
        self.1.lemma_serialize_injective(&other.1);

        // Finally, reconstruct the view equality from component view equalities
        assert(self.0.view_equal(&other.0));
        assert(self.1.view_equal(&other.1));
        assert(self.view_equal(other));
    }
}

} // verus!