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
        let s = self.ghost_serialize();
        let o = other.ghost_serialize();
        let n = s.len() as int;
        let a0 = self.0.ghost_serialize();
        let b0 = other.0.ghost_serialize();
        let a1 = self.1.ghost_serialize();
        let b1 = other.1.ghost_serialize();
        assert(s =~= a0 + a1);
        assert(o =~= b0 + b1);
        assert(a0.len() + a1.len() == n);
        if self.0.view_equal(&other.0) {
            self.0.lemma_same_views_serialize_the_same(&other.0);
            assert(a0 == b0);
            if self.1.view_equal(&other.1) {
                self.1.lemma_same_views_serialize_the_same(&other.1);
                assert(a1 == b1);
                assert(s == o);
                assert(o.subrange(0, n) == s);
            } else {
                assert(a1.len() <= b1.len());
                self.1.lemma_serialization_is_not_a_prefix_of(&other.1);
                assert(a1 != b1.subrange(0, a1.len() as int));
                assert(o.subrange(0, n) =~= b0 + b1.subrange(0, a1.len() as int));
                assert(b1.subrange(0, a1.len() as int) != a1);
                assert(s != o.subrange(0, n)) by {
                    assert(o.subrange(0, n) =~= b0 + b1.subrange(0, a1.len() as int));
                    assert(s =~= a0 + a1);
                    assert(a0 == b0);
                    if s == o.subrange(0, n) {
                        assert(a0 + a1 == b0 + b1.subrange(0, a1.len() as int));
                        assert(a0 == b0);
                        assert(a0 + a1 == a0 + b1.subrange(0, a1.len() as int));
                        assert(a1.len() == b1.subrange(0, a1.len() as int).len());
                        assert forall|i: int| 0 <= i < a1.len() implies a1[i] == b1.subrange(0, a1.len() as int)[i] by {
                            assert(a0 + a1 == a0 + b1.subrange(0, a1.len() as int));
                            assert((a0 + a1)[a0.len() + i] == a1[i]);
                            assert((a0 + b1.subrange(0, a1.len() as int))[a0.len() + i] == b1.subrange(0, a1.len() as int)[i]);
                        }
                        assert(a1 =~= b1.subrange(0, a1.len() as int));
                        assert(a1 == b1.subrange(0, a1.len() as int));
                    }
                }
            }
        } else {
            assert(a0.len() <= b0.len()) by {
                assert(s.len() <= o.len());
                assert(a0.len() + a1.len() == s.len());
                assert(b0.len() + b1.len() == o.len());
                assert(a0.len() + a1.len() <= b0.len() + b1.len());
                assert(a0.len() <= b0.len() + b1.len());
                if a0.len() > b0.len() {
                    assert(a0.len() >= b0.len() + 1);
                    assert(a0.len() + a1.len() >= b0.len() + 1 + a1.len());
                    assert(a1.len() <= b1.len());
                    assert(b0.len() + 1 + a1.len() <= b0.len() + b1.len());
                    assert(a0.len() + a1.len() <= b0.len() + b1.len());
                }
            }
            self.0.lemma_serialization_is_not_a_prefix_of(&other.0);
            assert(a0 != b0.subrange(0, a0.len() as int));
            assert(o.subrange(0, n) =~= b0.subrange(0, a0.len() as int) + o.subrange(a0.len() as int, n));
            assert(s != o.subrange(0, n)) by {
                assert(o.subrange(0, n) =~= b0.subrange(0, a0.len() as int) + o.subrange(a0.len() as int, n));
                assert(s =~= a0 + a1);
                if s == o.subrange(0, n) {
                    assert(a0 + a1 == b0.subrange(0, a0.len() as int) + o.subrange(a0.len() as int, n));
                    assert(a0.len() == b0.subrange(0, a0.len() as int).len());
                    assert forall|i: int| 0 <= i < a0.len() implies a0[i] == b0.subrange(0, a0.len() as int)[i] by {
                        assert((a0 + a1)[i] == a0[i]);
                        assert((b0.subrange(0, a0.len() as int) + o.subrange(a0.len() as int, n))[i] == b0.subrange(0, a0.len() as int)[i]);
                    }
                    assert(a0 =~= b0.subrange(0, a0.len() as int));
                    assert(a0 == b0.subrange(0, a0.len() as int));
                }
            }
        }
    }
}

} // verus!
