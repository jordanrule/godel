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
if self.ghost_serialize() == other.ghost_serialize().subrange(
        0,
        self.ghost_serialize().len() as int,
    ) {
        let a = self.0.ghost_serialize();
        let b = self.1.ghost_serialize();
        let c = other.0.ghost_serialize();
        let d = other.1.ghost_serialize();
        let la: int = a.len() as int;
        let lb: int = b.len() as int;
        let lc: int = c.len() as int;
        let ld: int = d.len() as int;

        assert(self.ghost_serialize() == a + b);
        assert(other.ghost_serialize() == c + d);
        assert((a + b).len() == la + lb);
        assert((c + d).len() == lc + ld);
        assert(la + lb <= lc + ld);

        if la <= lc {
            assert forall|i: int| 0 <= i < la implies a[i] == c.subrange(0, la)[i] by {
                assert(0 <= i < la);
                assert(i < la + lb);
                assert(i < lc + ld);
                assert((a + b)[i] == a[i]);
                assert((c + d).subrange(0, la + lb)[i] == (c + d)[i]);
                assert((c + d)[i] == c[i]);
                assert(c.subrange(0, la)[i] == c[i]);
            };
            assert(a =~= c.subrange(0, la));

            if !self.0.view_equal(&other.0) {
                self.0.lemma_serialization_is_not_a_prefix_of(&other.0);
                assert(false);
            } else {
                self.0.lemma_same_views_serialize_the_same(&other.0);
                assert(a == c);
                assert(la == lc);
                assert(lb <= ld);

                assert forall|i: int| 0 <= i < lb implies b[i] == d.subrange(0, lb)[i] by {
                    assert(0 <= i < lb);
                    assert(la + i < la + lb);
                    assert(la + i < lc + ld);
                    assert((a + b)[la + i] == b[i]);
                    assert((c + d).subrange(0, la + lb)[la + i] == (c + d)[la + i]);
                    assert((c + d)[la + i] == d[i]);
                    assert(d.subrange(0, lb)[i] == d[i]);
                };
                assert(b =~= d.subrange(0, lb));

                if !self.1.view_equal(&other.1) {
                    self.1.lemma_serialization_is_not_a_prefix_of(&other.1);
                    assert(false);
                } else {
                    assert(self.0.view_equal(&other.0));
                    assert(self.1.view_equal(&other.1));
                    assert(self.view_equal(other));
                    assert(false);
                }
            }
        } else {
            assert(lc < la);

            assert forall|i: int| 0 <= i < lc implies c[i] == a.subrange(0, lc)[i] by {
                assert(0 <= i < lc);
                assert(i < la);
                assert(i < la + lb);
                assert(i < lc + ld);
                assert((a + b)[i] == a[i]);
                assert((c + d).subrange(0, la + lb)[i] == (c + d)[i]);
                assert((c + d)[i] == c[i]);
                assert(a.subrange(0, lc)[i] == a[i]);
            };
            assert(c =~= a.subrange(0, lc));

            if !self.0.view_equal(&other.0) {
                self.0.lemma_view_equal_symmetric(&other.0);
                assert(!other.0.view_equal(&self.0));
                other.0.lemma_serialization_is_not_a_prefix_of(&self.0);
                assert(false);
            } else {
                self.0.lemma_same_views_serialize_the_same(&other.0);
                assert(a == c);
                assert(la == lc);
                assert(false);
            }
        }
    }

    assert(self.ghost_serialize() != other.ghost_serialize().subrange(
        0,
        self.ghost_serialize().len() as int,
    ));
}
}

} // verus!
