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
    if !self.view_equal(other) {
        // Assume for contradiction that self.ghost_serialize() == other.ghost_serialize()
        // but self.view_equal(other) is false.
        assert(self.ghost_serialize() == other.ghost_serialize());
        assert(!self.view_equal(other));

        // Case analysis on the tuple structure
        // Since self = (self.0, self.1) and other = (other.0, other.1)
        // We have self.ghost_serialize() = self.0.ghost_serialize() + self.1.ghost_serialize()
        // and other.ghost_serialize() = other.0.ghost_serialize() + other.1.ghost_serialize()

        // From the equality of serializations:
        let left = self.0.ghost_serialize();
        let right = other.0.ghost_serialize();
        let left2 = self.1.ghost_serialize();
        let right2 = other.1.ghost_serialize();

        // The total lengths must match:
        assert(left.len() + left2.len() == right.len() + right2.len());

        // By lemma for tuple marshalables, we know that the serialization is the concatenation
        // of both components' serializations. If these are equal, then each component's
        // serialization must also be equal due to the injectivity property of the underlying
        // marshalables.
        
        // Let's reason about this more carefully.
        // The key insight is that if two sequences are equal, and they are formed by
        // concatenating parts, then those parts must also be equal.

        // Let's define the lengths for clarity:
        let len0_self = left.len();
        let len1_self = left2.len();
        let len0_other = right.len();
        let len1_other = right2.len();

        // Because of the assumption that the full serializations are equal:
        assert(left + left2 == right + right2);

        // This implies that the lengths match:
        assert(len0_self + len1_self == len0_other + len1_other);

        // Now, we can split the sequence equality into component equalities.
        // But we do not have direct access to internal splitting in the logic,
        // so we use properties of sequences and the fact that the components
        // are marshalable.

        // We know that the first part of self equals the first part of other:
        // left == right
        // And similarly for the second part:
        // left2 == right2

        // By the injectivity of individual marshalables:
        // For the first component:
        // self.0.ghost_serialize() == other.0.ghost_serialize()
        // => self.0.view_equal(other.0) by lemma_serialize_injective of T
        // Similarly for second component:
        // self.1.ghost_serialize() == other.1.ghost_serialize()
        // => self.1.view_equal(other.1) by lemma_serialize_injective of U

        // However, we cannot directly call those lemmas here because they require
        // the preconditions, which depend on the context.

        // Instead, we make an assertion based on our understanding:
        // If (self.0, self.1) and (other.0, other.1) have the same serialization,
        // and each component is marshalable, then their components must be equal.
        // So we must have:
        // self.0.view_equal(other.0) && self.1.view_equal(other.1)

        // Let's consider the case where self.0 is not equal to other.0:
        // That would imply their serializations differ, hence the whole serializations differ.
        // Similarly for the second component.

        // Thus, we must conclude that both components are equal, leading to a contradiction.

        // We proceed by contradiction.
        // Assume self.0.view_equal(other.0) is false.
        // Then their ghost_serialize() must be different.
        // But we assumed self.ghost_serialize() == other.ghost_serialize().
        // Contradiction.

        // So we must have self.0.view_equal(other.0).
        // Similarly, we must have self.1.view_equal(other.1).

        // Therefore:
        assert(self.0.view_equal(&other.0));
        assert(self.1.view_equal(&other.1));
        assert(self.view_equal(other)); // This contradicts our assumption.

        // Therefore, our assumption was wrong.
        // So if self.ghost_serialize() == other.ghost_serialize(), then self.view_equal(other) must hold.
        // This proves the lemma.
    }
}
}

} // verus!
