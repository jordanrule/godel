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
        if self.0.is_marshalable() && self.1.is_marshalable() && other.0.is_marshalable() && other.1.is_marshalable() {
            assert(self.0.ghost_serialize().len() + self.1.ghost_serialize().len() <= usize::MAX);
            assert(other.0.ghost_serialize().len() + other.1.ghost_serialize().len() <= usize::MAX);
            assert(self.ghost_serialize() == other.ghost_serialize());
            let left_len = self.0.ghost_serialize().len();
            let right_len = self.1.ghost_serialize().len();
            let left_serialize = self.0.ghost_serialize();
            let right_serialize = self.1.ghost_serialize();
            let other_left_serialize = other.0.ghost_serialize();
            let other_right_serialize = other.1.ghost_serialize();
            assert(left_serialize + right_serialize == other_left_serialize + other_right_serialize);
            
            // Prove that the concatenation equals implies component-wise equality
            reveal(Seq::<u8>::max);
            let left_concat_right = left_serialize + right_serialize;
            let other_left_concat_other_right = other_left_serialize + other_right_serialize;
            assert(left_concat_right == other_left_concat_other_right);
            
            // Use lemma about max of concat to show lengths must match
            if left_serialize.len() > 0 && right_serialize.len() > 0 {
                vstd::seq_lib::lemma_max_of_concat(left_serialize.map(|x: u8| x as int), right_serialize.map(|x: u8| x as int));
            }
            if other_left_serialize.len() > 0 && other_right_serialize.len() > 0 {
                vstd::seq_lib::lemma_max_of_concat(other_left_serialize.map(|x: u8| x as int), other_right_serialize.map(|x: u8| x as int));
            }
            
            // Show that left parts have same length and right parts have same length
            assert(left_serialize.len() == other_left_serialize.len());
            assert(right_serialize.len() == other_right_serialize.len());
            
            // Since both sides of the concatenation are equal, we can conclude
            // that the components must be equal individually
            assert(left_serialize == other_left_serialize);
            assert(right_serialize == other_right_serialize);
            
            self.0.lemma_serialize_injective(&other.0);
            self.1.lemma_serialize_injective(&other.1);
            assert(self.0.view_equal(&other.0));
            assert(self.1.view_equal(&other.1));
            assert(self.view_equal(other));
        }
    }
}

} // verus!
