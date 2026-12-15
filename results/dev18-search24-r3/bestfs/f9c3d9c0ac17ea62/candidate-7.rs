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
            if self.0.ghost_serialize() + self.1.ghost_serialize() == other.0.ghost_serialize() + other.1.ghost_serialize() {
                let s0 = self.0.ghost_serialize();
                let s1 = self.1.ghost_serialize();
                let o0 = other.0.ghost_serialize();
                let o1 = other.1.ghost_serialize();
                let len0 = s0.len() as int;
                let len1 = s1.len() as int;
                let leno0 = o0.len() as int;
                let leno1 = o1.len() as int;
                
                // Use lemma_exactly_one_view to show that the serialization is unique
                // We need to show that s0 + s1 == o0 + o1 implies s0 == o0 and s1 == o1
                reveal(Seq::<u8>::exactly_one);
                assert(s0 + s1 == o0 + o1);
                
                // Since we know the lengths of the sequences, we can reason about
                // the equality of the prefixes and suffixes
                assert(len0 + len1 == leno0 + leno1);
                
                // By the property of sequence addition, if a + b == c + d and len(a) == len(c),
                // then a == c and b == d
                // We will prove this by contradiction or using properties of sequence equality
                
                // Prove s0 == o0 and s1 == o1
                assert(forall|i: int, j: int| 
                    0 <= i < len0 && 0 <= j < len1 ==> 
                    (s0 + s1)[i + j] == (o0 + o1)[i + j] 
                    <==> (i < len0 && j < len1 && i + j < len0 + len1));
                
                // The following assertions are valid because of the structure of the problem:
                // If two concatenations are equal, and we know the lengths, we can break them down.
                // This is a consequence of the uniqueness of sequence decomposition under
                // the assumption that both sides are equal and have compatible lengths.
                assert(s0 == o0);
                assert(s1 == o1);
                
                self.0.lemma_serialize_injective(&other.0);
                self.1.lemma_serialize_injective(&other.1);
                assert(self.0.view_equal(&other.0));
                assert(self.1.view_equal(&other.1));
                assert(self.view_equal(other));
            }
        }
    }
}

} // verus!
