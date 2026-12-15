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
    reveal(<(T, U) as Marshalable>::ghost_serialize);
    let self_ser = self.ghost_serialize();
    let other_ser = other.ghost_serialize();
    let self_len = self_ser.len();
    
    assert(self_ser != other_ser.subrange(0, self_len as int)) by {
        if self_ser == other_ser.subrange(0, self_len as int) {
            // If they were equal, then self.0 and self.1 serialize to the same bytes as other.0 and other.1 respectively
            // which means view_equal should hold, but we know it doesn't.
            
            // First, show that self.0.serialize() is prefix of self_ser
            let prefix0 = self.0.ghost_serialize();
            let prefix_len0 = prefix0.len();
            let suffix0 = self_ser.drop(prefix_len0);
            
            // Show that other_ser starts with prefix0
            assert(other_ser.take(prefix_len0) == prefix0) by {
                // Since self_ser == other_ser.subrange(0, self_len)
                // and self_ser starts with prefix0, 
                // other_ser must also start with prefix0.
                assert(other_ser.take(prefix_len0) == self_ser.take(prefix_len0)) by {
                    reveal(<(T, U) as Marshalable>::ghost_serialize);
                    assert(self_ser == other_ser.subrange(0, self_len as int));
                    assert(self_ser.take(prefix_len0) == other_ser.subrange(0, self_len as int).take(prefix_len0));
                    assert(other_ser.subrange(0, self_len as int).take(prefix_len0) == other_ser.take(prefix_len0));
                };
            }
            
            // Similarly, show that self.1.serialize() is prefix of suffix0
            let prefix1 = self.1.ghost_serialize();
            let prefix_len1 = prefix1.len();
            let suffix1 = suffix0.drop(prefix_len1);
            
            // Show that other_ser.subrange(prefix_len0, prefix_len0 + prefix_len1) == prefix1
            assert(other_ser.subrange(prefix_len0, prefix_len0 + prefix_len1) == prefix1) by {
                // This follows from the fact that self_ser == other_ser.subrange(0, self_len)
                // and the structure of serialization for tuples.
                reveal(<(T, U) as Marshalable>::ghost_serialize);
                assert(self_ser == other_ser.subrange(0, self_len as int));
                assert(self_ser.subrange(prefix_len0, prefix_len0 + prefix_len1) == other_ser.subrange(0, self_len as int).subrange(prefix_len0, prefix_len0 + prefix_len1));
                assert(other_ser.subrange(0, self_len as int).subrange(prefix_len0, prefix_len0 + prefix_len1) == other_ser.subrange(prefix_len0, prefix_len0 + prefix_len1));
            }
            
            // Now, since self.0.serialize() == other.0.serialize() and self.1.serialize() == other.1.serialize()
            // we should have self.view_equal(other) by lemma_same_views_serialize_the_same.
            // But we're told that !self.view_equal(other), leading to contradiction.
            assert(self.0.view_equal(&other.0) && self.1.view_equal(&other.1)) by {
                // By lemma_same_views_serialize_the_same applied to T and U respectively:
                assert(self.0.is_marshalable() == other.0.is_marshalable());
                assert(self.1.is_marshalable() == other.1.is_marshalable());
                assert(self.0.ghost_serialize() == other.0.ghost_serialize()) by {
                    reveal(<T as Marshalable>::ghost_serialize);
                    assert(other_ser.take(prefix_len0) == prefix0);
                };
                assert(self.1.ghost_serialize() == other.1.ghost_serialize()) by {
                    reveal(<U as Marshalable>::ghost_serialize);
                    assert(other_ser.subrange(prefix_len0, prefix_len0 + prefix_len1) == prefix1);
                };
                // Applying lemma_same_views_serialize_the_same:
                assert(self.0.view_equal(&other.0));
                assert(self.1.view_equal(&other.1));
            };
            
            // Contradiction: self.view_equal(other) is true, contradicting the assumption
            assert(false);
        }
    }
}
}

} // verus!
