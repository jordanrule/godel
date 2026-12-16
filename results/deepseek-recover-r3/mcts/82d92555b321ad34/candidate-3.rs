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
        let a0 = self.0.ghost_serialize();
        let a1 = self.1.ghost_serialize();
        let b0 = other.0.ghost_serialize();
        let b1 = other.1.ghost_serialize();
        let a = a0 + a1;
        let b = b0 + b1;
        assert(a == self.ghost_serialize());
        assert(b == other.ghost_serialize());
        assert(a.len() == a0.len() + a1.len());
        assert(b.len() == b0.len() + b1.len());
        assert(a.len() <= b.len());

        if a0.len() <= b0.len() {
            assert(a0 == b0.subrange(0, a0.len() as int)) by {
                if a0 != b0.subrange(0, a0.len() as int) {
                    self.0.lemma_serialization_is_not_a_prefix_of(&other.0);
                    assert(false);
                }
            }
            assert(a == b.subrange(0, a.len() as int)) by {
                assert(b.subrange(0, a.len() as int) == b0.subrange(0, a0.len() as int)
                    + b1.subrange(0, a1.len() as int)) by {
                    assert(b.subrange(0, a.len() as int) == b.take(a.len() as int));
                    assert(b.take(a.len() as int) == (b0 + b1).take(a0.len() as int + a1.len() as int));
                    assert((b0 + b1).take(a0.len() as int + a1.len() as int)
                        == b0.take(a0.len() as int) + b1.take(a1.len() as int));
                }
                assert(b0.take(a0.len() as int) == b0.subrange(0, a0.len() as int));
                assert(b1.take(a1.len() as int) == b1.subrange(0, a1.len() as int));
                assert(a1 == b1.subrange(0, a1.len() as int)) by {
                    if a1 != b1.subrange(0, a1.len() as int) {
                        self.1.lemma_serialization_is_not_a_prefix_of(&other.1);
                        assert(false);
                    }
                }
                assert(a0 + a1 == b0.subrange(0, a0.len() as int) + b1.subrange(0, a1.len() as int));
            }
            assert(false);
        } else {
            assert(a0 == b0 + b1.take(a0.len() as int - b0.len() as int)) by {
                if a0 != b0 + b1.take(a0.len() as int - b0.len() as int) {
                    self.0.lemma_serialization_is_not_a_prefix_of(&other.0);
                    assert(false);
                }
            }
            assert(a == b.subrange(0, a.len() as int)) by {
                assert(b.subrange(0, a.len() as int) == b.take(a.len() as int));
                assert(b.take(a.len() as int) == (b0 + b1).take(a0.len() as int + a1.len() as int));
                assert((b0 + b1).take(a0.len() as int + a1.len() as int)
                    == b0.take(a0.len() as int) + b1.take(a1.len() as int)) by {
                    if a0.len() as int <= b0.len() {
                        assert(b0.take(a0.len() as int) == b0.subrange(0, a0.len() as int));
                    } else {
                        assert(b0.take(a0.len() as int) == b0);
                    }
                }
                if a0.len() as int <= b0.len() {
                    assert(b0.take(a0.len() as int) == b0.subrange(0, a0.len() as int));
                    assert(a0 == b0.subrange(0, a0.len() as int)) by {
                        if a0 != b0.subrange(0, a0.len() as int) {
                            self.0.lemma_serialization_is_not_a_prefix_of(&other.0);
                            assert(false);
                        }
                    }
                    assert(a1 == b1.subrange(0, a1.len() as int)) by {
                        if a1 != b1.subrange(0, a1.len() as int) {
                            self.1.lemma_serialization_is_not_a_prefix_of(&other.1);
                            assert(false);
                        }
                    }
                } else {
                    assert(b0.take(a0.len() as int) == b0);
                    assert(b1.take(a1.len() as int) == b1.subrange(0, a1.len() as int)) by {
                        assert(a1.len() as int <= b1.len() as int);
                        assert(a1 == b1.subrange(0, a1.len() as int)) by {
                            if a1 != b1.subrange(0, a1.len() as int) {
                                self.1.lemma_serialization_is_not_a_prefix_of(&other.1);
                                assert(false);
                            }
                        }
                    }
                    assert(a0 + a1 == b0 + b1.subrange(0, a1.len() as int));
                }
            }
            assert(false);
        }
    }
}

} // verus!
