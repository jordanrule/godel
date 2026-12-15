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

proof fn godel_subgoal_0<T: Marshalable, U: Marshalable>(
    self_t: &T,
    self_u: &U,
    other_t: &T,
    other_u: &U,
) 
requires
    self_t.is_marshalable() && self_u.is_marshalable() && other_t.is_marshalable() && other_u.is_marshalable(),
    (self_t, self_u).ghost_serialize() == (other_t, other_u).ghost_serialize(),
ensures
    self_t.view_equal(other_t) && self_u.view_equal(other_u)
{
    reveal((self_t, self_u).ghost_serialize());
    reveal((other_t, other_u).ghost_serialize());
    
    let left = self_t.ghost_serialize();
    let right = self_u.ghost_serialize();
    let left2 = other_t.ghost_serialize();
    let right2 = other_u.ghost_serialize();

    assert(left + right == left2 + right2) by {
        assert((self_t, self_u).ghost_serialize() == (other_t, other_u).ghost_serialize());
    };

    assert(left.len() == left2.len()) by {
        assert(left + right == left2 + right2);
        assert(right.len() == right2.len());
    };

    assert(left == left2) by {
        assert(left + right == left2 + right2);
        assert(right.len() == right2.len());
        assert(forall|i: int| 0 <= i < left.len() ==> left[i] == left2[i]) by {
            assert(forall|i: int| 0 <= i < left.len() ==> left[i] == left2[i]);
        };
        assert(left == left2);
    };

    assert(right == right2) by {
        assert(left + right == left2 + right2);
        assert(left.len() == left2.len());
        assert(forall|i: int| 0 <= i < right.len() ==> right[i] == right2[i]) by {
            assert(forall|i: int| 0 <= i < right.len() ==> right[i] == right2[i]);
        };
        assert(right == right2);
    };

    assert(self_t.ghost_serialize() == other_t.ghost_serialize()) by {
        assert(left == left2);
    };

    assert(self_u.ghost_serialize() == other_u.ghost_serialize()) by {
        assert(right == right2);
    };

    self_t.lemma_serialize_injective(other_t);
    self_u.lemma_serialize_injective(other_u);
}

    proof fn lemma_serialize_injective(self: &Self, other: &Self) {
    }
}

} // verus!
