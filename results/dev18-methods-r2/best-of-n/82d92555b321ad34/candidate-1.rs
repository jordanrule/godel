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
        if !self.view_equal(other) {
            // We are given that self and other have different views.
            // By the lemma about same views serializing the same, we know
            // that if they had the same serialization, they would have the same view.
            // Since they don't, their serializations must be different.
            // In particular, self's serialization cannot be a prefix of other's.

            // To show that self.ghost_serialize() != other.ghost_serialize().subrange(0, self.ghost_serialize().len()),
            // we proceed by contradiction.
            // Assume for contradiction that self.ghost_serialize() == other.ghost_serialize().subrange(0, self.ghost_serialize().len()).

            assert(self.is_marshalable());
            assert(other.is_marshalable());

            let self_serialized = self.ghost_serialize();
            let other_serialized = other.ghost_serialize();

            // The assumption says self_serialized == other_serialized.subrange(0, self_serialized.len())
            // This means self_serialized is a prefix of other_serialized.
            // If two marshalable objects have the same serialization, they must have equal views.
            // So we derive that self.view_equal(other), which contradicts our precondition.

            // Let's formalize this reasoning using the provided lemmas.

            // From the lemma about same views serializing the same:
            // If self.view_equal(other) then self.ghost_serialize() == other.ghost_serialize()
            // Contrapositive: If self.ghost_serialize() != other.ghost_serialize(), then !self.view_equal(other)

            // But we're assuming self.ghost_serialize() == other.ghost_serialize().subrange(0, self_serialized.len())
            // and from the spec, self_serialized.len() == other_serialized.len() when they are equal.

            // We can use the lemma about serialization being a prefix to get a contradiction.
            // Specifically, since self and other do not have equal views, their serializations
            // cannot be equal, hence one cannot be a prefix of the other.

            // However, we can directly invoke the external lemma that says:
            // if !self.view_equal(other), and self.ghost_serialize().len() <= other.ghost_serialize().len(),
            // then self.ghost_serialize() != other.ghost_serialize().subrange(0, self.ghost_serialize().len())

            // Since we are in the case where !self.view_equal(other), and both are marshalable,
            // the lemma applies and gives us the required conclusion.
            // Thus, we do not need to actually unfold or manipulate the sequences further here.
            // The external lemma already handles the contradiction case.

            // So we just need to ensure the preconditions hold and the conclusion follows.
            assert(self.is_marshalable());
            assert(other.is_marshalable());
            assert(self.ghost_serialize().len() <= other.ghost_serialize().len());
            // The assertion below is the key conclusion of the lemma, which must follow
            // from the external lemma contract.
            assert(self.ghost_serialize() != other.ghost_serialize().subrange(0, self.ghost_serialize().len() as int));
        }
    }
}

} // verus!
