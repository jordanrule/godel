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
        let a = self.0.ghost_serialize();
        let b = self.1.ghost_serialize();
        let c = other.0.ghost_serialize();
        let d = other.1.ghost_serialize();
        let la = a.len();
        let lb = b.len();
        let lc = c.len();
        let ld = d.len();
        assert(self.ghost_serialize() == a + b);
        assert(other.ghost_serialize() == c + d);
        assert(self.ghost_serialize().len() == la + lb);
        assert(other.ghost_serialize().len() == lc + ld);
        if self.0.view_equal(&other.0) {
            self.0.lemma_same_views_serialize_the_same(&other.0);
            assert(a == c);
            assert(la == lc);
            if self.1.view_equal(&other.1) {
                self.1.lemma_same_views_serialize_the_same(&other.1);
                assert(b == d);
                assert(lb == ld);
                assert(self.ghost_serialize() == other.ghost_serialize());
                assert(other.ghost_serialize().subrange(0, (la + lb) as int) == a + b);
            } else {
                assert(!self.1.view_equal(&other.1));
                assert(self.1.view_equal(&other.1) == other.1.view_equal(&self.1));
                assert(!other.1.view_equal(&self.1));
                if lb <= ld {
                    self.1.lemma_serialization_is_not_a_prefix_of(&other.1);
                    assert(b != d.subrange(0, lb as int));
                    assert((a + b).subrange(0, (la + lb) as int) == a + b);
                    assert((c + d).subrange(0, (la + lb) as int) == c + d.subrange(0, lb as int));
                    assert(a + b != c + d.subrange(0, lb as int));
                } else {
                    other.1.lemma_serialization_is_not_a_prefix_of(&self.1);
                    assert(d != b.subrange(0, ld as int));
                    assert((a + b).subrange(0, (la + ld) as int) == a + b.subrange(0, ld as int));
                    assert((c + d).subrange(0, (la + ld) as int) == c + d);
                    assert(a + b.subrange(0, ld as int) != c + d);
                    assert(a + b != c + d);
                }
            }
        } else {
            assert(!self.0.view_equal(&other.0));
            assert(self.0.view_equal(&other.0) == other.0.view_equal(&self.0));
            assert(!other.0.view_equal(&self.0));
            if la <= lc {
                self.0.lemma_serialization_is_not_a_prefix_of(&other.0);
                assert(a != c.subrange(0, la as int));
                assert((a + b).subrange(0, la as int) == a);
                assert((c + d).subrange(0, la as int) == c.subrange(0, la as int));
                assert(a + b != (c + d).subrange(0, la as int));
                assert((c + d).subrange(0, (la + lb) as int) == c.subrange(0, la as int));
            } else {
                other.0.lemma_serialization_is_not_a_prefix_of(&self.0);
                assert(c != a.subrange(0, lc as int));
                assert((a + b).subrange(0, lc as int) == a.subrange(0, lc as int));
                assert((c + d).subrange(0, lc as int) == c);
                assert((a + b).subrange(0, (la + lb) as int) == a + b);
                assert((c + d).subrange(0, (la + lb) as int) == c + d.subrange(0, (la + lb - lc) as int));
                assert(c + d.subrange(0, (la + lb - lc) as int) != a + b);
            }
        }
    }
}

} // verus!
