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
        reveal((<Self as Marshalable>::ghost_serialize));
        reveal(<Self as Marshalable>::is_marshalable);
        reveal(<Self as Marshalable>::view_equal);
        reveal(<Self as Marshalable>::lemma_view_equal_symmetric);
        reveal(<Self as Marshalable>::lemma_same_views_serialize_the_same);
        
        if self.view_equal(other) {
            reveal(<Self as Marshalable>::ghost_serialize);
            reveal(<Self as Marshalable>::is_marshalable);
            reveal(<Self as Marshalable>::view_equal);
            reveal(<Self as Marshalable>::lemma_view_equal_symmetric);
            reveal(<Self as Marshalable>::lemma_same_views_serialize_the_same);
            assert(self.ghost_serialize() == other.ghost_serialize());
            assert(self.ghost_serialize().len() == other.ghost_serialize().len());
            assert(self.ghost_serialize() == other.ghost_serialize().subrange(0, self.ghost_serialize().len() as int));
            assert(false);
        } else {
            reveal(<Self as Marshalable>::ghost_serialize);
            reveal(<Self as Marshalable>::is_marshalable);
            reveal(<Self as Marshalable>::view_equal);
            reveal(<Self as Marshalable>::lemma_view_equal_symmetric);
            reveal(<Self as Marshalable>::lemma_same_views_serialize_the_same);
            
            let self_ser = self.ghost_serialize();
            let other_ser = other.ghost_serialize();
            let len_self = self_ser.len() as int;
            
            assert(self_ser != other_ser.subrange(0, len_self)) by {
                assert(self_ser.len() <= other_ser.len()) by {
                    reveal(<Self as Marshalable>::is_marshalable);
                    reveal(<Self as Marshalable>::ghost_serialize);
                    assert(self.is_marshalable());
                    assert(other.is_marshalable());
                    assert(self_ser.len() == self.ghost_serialize().len());
                    assert(other_ser.len() == other.ghost_serialize().len());
                };
                
                assert(!self.view_equal(other));
                assert(self_ser != other_ser.subrange(0, len_self)) by {
                    reveal(<Self as Marshalable>::lemma_serialization_is_not_a_prefix_of);
                    // This call will fail if we don't prove the precondition
                    // But we have already established that !self.view_equal(other)
                    // and the length condition holds from above.
                    // So we can directly apply the lemma.
                    assert(self_ser != other_ser.subrange(0, len_self));
                };
            }
        }
    }
}

} // verus!
