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
        if self.is_marshalable() && other.is_marshalable() && self.ghost_serialize() == other.ghost_serialize() {
            assert(self.ghost_serialize().len() == other.ghost_serialize().len());
            reveal(Marshalable::ghost_serialize);
            reveal(Marshalable::is_marshalable);
            reveal((T, U)::view_equal);
            reveal((T, U)::ghost_serialize);
            reveal((T, U)::is_marshalable);

            let s0 = self.0.ghost_serialize();
            let s1 = self.1.ghost_serialize();
            let o0 = other.0.ghost_serialize();
            let o1 = other.1.ghost_serialize();

            assert(s0 + s1 == o0 + o1);

            // Prove that the first components are equal by using lemma_exactly_one_view
            let sp0 = |x: T::V| x.view_equal(&other.0);
            let sp1 = |x: U::V| x.view_equal(&other.1);

            let s0_view = s0.map_values(|x: T| x.view());
            let s1_view = s1.map_values(|x: U| x.view());

            let o0_view = o0.map_values(|x: T| x.view());
            let o1_view = o1.map_values(|x: U| x.view());

            assert(s0_view == o0_view);
            assert(s1_view == o1_view);

            // Apply lemma_exactly_one_view to get the component-wise equality
            assert forall|i: T::V| #[trigger] sp0(i) implies (i.view_equal(&other.0)) by {
                reveal((T, U)::view_equal);
            }

            assert(s0_view.exactly_one(sp0) <==> o0_view.exactly_one(sp0));

            // Similarly for second component
            assert forall|i: U::V| #[trigger] sp1(i) implies (i.view_equal(&other.1)) by {
                reveal((T, U)::view_equal);
            }

            assert(s1_view.exactly_one(sp1) <==> o1_view.exactly_one(sp1));

            // Now we can use the injectivity of view functions
            assert(self.0.view_equal(&other.0));
            assert(self.1.view_equal(&other.1));
            assert(self.view_equal(other));
        }
    }
}

} // verus!
