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

proof fn lemma_seq_add_cancel(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    requires
        a + b == c + b,
    ensures
        a == c,
{
    reveal(Seq::<u8>::add);
    assert(a =~= c) by {
        let eq = a + b == c + b;
        assert(a.len() + b.len() == c.len() + b.len()) by {
            reveal(Seq::<u8>::add);
            assert(a.len() + b.len() == (a + b).len());
            assert(c.len() + b.len() == (c + b).len());
            assert((a + b).len() == (c + b).len());
        };
        assert forall|i: int| 0 <= i < a.len() implies a[i] == c[i] by {
            assert(0 <= i < a.len() ==> 0 <= i < (a + b).len()) by {
                reveal(Seq::<u8>::add);
                assert(i < a.len() ==> i < (a + b).len());
            };
            assert(0 <= i < (a + b).len() ==> a[i] == (a + b)[i]) by {
                reveal(Seq::<u8>::add);
            };
            assert(0 <= i < (c + b).len() ==> c[i] == (c + b)[i]) by {
                reveal(Seq::<u8>::add);
            };
            assert((a + b)[i] == (c + b)[i]) by {
                assert(eq ==> (a + b)[i] == (c + b)[i]);
            };
        };
        assert forall|i: int| a.len() <= i < a.len() implies a[i] == c[i] by {
            assert(i < a.len() || i >= a.len());
        };
        assert(a == c);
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

proof fn lemma_seq_add_cancel(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    requires
        a + b == c + b,
    ensures
        a == c,
{
    reveal(Seq::<u8>::add);
    assert(a =~= c) by {
        let eq = a + b == c + b;
        assert(a.len() + b.len() == c.len() + b.len()) by {
            reveal(Seq::<u8>::add);
            assert(a.len() + b.len() == (a + b).len());
            assert(c.len() + b.len() == (c + b).len());
            assert((a + b).len() == (c + b).len());
        };
        assert forall|i: int| 0 <= i < a.len() implies a[i] == c[i] by {
            assert(0 <= i < a.len() ==> 0 <= i < (a + b).len()) by {
                reveal(Seq::<u8>::add);
                assert(i < a.len() ==> i < (a + b).len());
            };
            assert(0 <= i < (a + b).len() ==> a[i] == (a + b)[i]) by {
                reveal(Seq::<u8>::add);
            };
            assert(0 <= i < (c + b).len() ==> c[i] == (c + b)[i]) by {
                reveal(Seq::<u8>::add);
            };
            assert((a + b)[i] == (c + b)[i]) by {
                assert(eq ==> (a + b)[i] == (c + b)[i]);
            };
        };
        assert forall|i: int| a.len() <= i < a.len() implies a[i] == c[i] by {
            assert(i < a.len() || i >= a.len());
        };
        assert(a == c);
    }
}

    proof fn lemma_serialize_injective(self: &Self, other: &Self) {
        if self.0.is_marshalable() && self.1.is_marshalable() && other.0.is_marshalable() && other.1.is_marshalable() {
            if self.0.ghost_serialize() + self.1.ghost_serialize() == other.0.ghost_serialize() + other.1.ghost_serialize() {
                lemma_seq_add_cancel(self.0.ghost_serialize(), self.1.ghost_serialize(), other.0.ghost_serialize());
                lemma_seq_add_cancel(self.1.ghost_serialize(), self.0.ghost_serialize(), other.1.ghost_serialize());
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
