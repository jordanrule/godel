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
        let a = self.0.ghost_serialize();
        let b = self.1.ghost_serialize();
        let c = other.0.ghost_serialize();
        let d = other.1.ghost_serialize();
        assert(a + b == c + d);
        if a.len() <= c.len() {
            assert(c.subrange(0, a.len() as int) == a) by {
                assert(a + b == c + d);
                assert(c.subrange(0, a.len() as int) + c.subrange(a.len() as int, c.len() as int) == c);
                assert(a + b == (c.subrange(0, a.len() as int) + c.subrange(a.len() as int, c.len() as int)) + d);
                assert(a + b == c.subrange(0, a.len() as int) + (c.subrange(a.len() as int, c.len() as int) + d));
                assert(a.len() == c.subrange(0, a.len() as int).len());
                assert(a == c.subrange(0, a.len() as int));
            }
            self.0.lemma_serialization_is_not_a_prefix_of(&other.0);
            assert(self.0.view_equal(&other.0));
            self.0.lemma_serialize_injective(&other.0);
            assert(a == c);
            assert(b == d) by {
                assert(a + b == c + d);
                assert(a == c);
                assert(a.len() == c.len());
                assert forall|i: int| 0 <= i < b.len() implies b[i] == d[i] by {
                    assert((a + b)[a.len() + i] == b[i]);
                    assert((c + d)[c.len() + i] == d[i]);
                    assert(a.len() + i == c.len() + i);
                }
                assert(b =~= d);
            }
            self.1.lemma_serialize_injective(&other.1);
            assert(self.1.view_equal(&other.1));
        } else {
            assert(a.subrange(0, c.len() as int) == c) by {
                assert(a + b == c + d);
                assert(a.subrange(0, c.len() as int) + a.subrange(c.len() as int, a.len() as int) == a);
                assert(a + b == (a.subrange(0, c.len() as int) + a.subrange(c.len() as int, a.len() as int)) + b);
                assert(a + b == a.subrange(0, c.len() as int) + (a.subrange(c.len() as int, a.len() as int) + b));
                assert(c.len() == a.subrange(0, c.len() as int).len());
                assert(c == a.subrange(0, c.len() as int));
            }
            other.0.lemma_serialization_is_not_a_prefix_of(&self.0);
            assert(other.0.view_equal(&self.0));
            other.0.lemma_serialize_injective(&self.0);
            assert(c == a);
            assert(b == d) by {
                assert(a + b == c + d);
                assert(c == a);
                assert(a.len() == c.len());
                assert forall|i: int| 0 <= i < b.len() implies b[i] == d[i] by {
                    assert((a + b)[a.len() + i] == b[i]);
                    assert((c + d)[c.len() + i] == d[i]);
                    assert(a.len() + i == c.len() + i);
                }
                assert(b =~= d);
            }
            self.1.lemma_serialize_injective(&other.1);
            assert(self.1.view_equal(&other.1));
        }
    }
}

} // verus!
