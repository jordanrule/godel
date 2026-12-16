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
        let a = self.0.ghost_serialize();
        let b = other.0.ghost_serialize();
        let c = self.1.ghost_serialize();
        let d = other.1.ghost_serialize();
        let la = a.len() as int;
        let lb = b.len() as int;
        let lc = c.len() as int;
        assert(s == a + c);
        assert(o == b + d);
        assert(0 <= n <= o.len());
        assert(o.subrange(0, n) =~= o.take(n));
        if s =~= o.subrange(0, n) {
            assert forall|x: int| 0 <= x < n implies s[x] == o.subrange(0, n)[x] by {
                if 0 <= x < n {
                    assert(o.subrange(0, n)[x] == o[x]);
                }
            }
            if la <= lb {
                assert(a =~= b.subrange(0, la)) by {
                    assert forall|x: int| 0 <= x < la implies a[x] == b.subrange(0, la)[x] by {
                        if 0 <= x < la {
                            assert(a[x] == s[x]);
                            assert(b[x] == o[x]);
                            assert(o.subrange(0, n)[x] == o[x]);
                            assert(b.subrange(0, la)[x] == b[x]);
                        }
                    }
                }
                if self.0.view_equal(&other.0) {
                    self.0.lemma_same_views_serialize_the_same(&other.0);
                    assert(a == b);
                    assert(la == lb);
                    if self.1.view_equal(&other.1) {
                        self.1.lemma_same_views_serialize_the_same(&other.1);
                        assert(c == d);
                        assert(s =~= o);
                        assert(s.len() == o.len());
                        assert(o.subrange(0, n) =~= o);
                        assert(false);
                    } else {
                        assert(s.len() == a.len() + c.len());
                        assert(o.len() == b.len() + d.len());
                        assert(c.len() <= d.len());
                        assert(c.len() as int == lc);
                        assert(d.subrange(0, lc).len() as int == lc);
                        assert(c =~= d.subrange(0, lc)) by {
                            assert forall|x: int| 0 <= x < lc implies c[x] == d.subrange(0, lc)[x] by {
                                if 0 <= x < lc {
                                    assert(0 <= la + x < n);
                                    assert(la + x < o.len());
                                    assert(s[la + x] == c[x]);
                                    assert(o[la + x] == d[x]);
                                    assert(o.subrange(0, n)[la + x] == o[la + x]);
                                    assert(s[la + x] == o.subrange(0, n)[la + x]);
                                    assert(d.subrange(0, lc)[x] == d[x]);
                                }
                            }
                        }
                        self.1.lemma_serialization_is_not_a_prefix_of(&other.1);
                        assert(false);
                    }
                } else {
                    self.0.lemma_serialization_is_not_a_prefix_of(&other.0);
                    assert(false);
                }
            } else {
                assert(b =~= a.subrange(0, lb)) by {
                    assert forall|x: int| 0 <= x < lb implies b[x] == a.subrange(0, lb)[x] by {
                        if 0 <= x < lb {
                            assert(b[x] == o[x]);
                            assert(a[x] == s[x]);
                            assert(o.subrange(0, n)[x] == o[x]);
                            assert(a.subrange(0, lb)[x] == a[x]);
                        }
                    }
                }
                if other.0.view_equal(&self.0) {
                    other.0.lemma_view_equal_symmetric(&self.0);
                    self.0.lemma_same_views_serialize_the_same(&other.0);
                    assert(a == b);
                    assert(la == lb);
                    assert(false);
                } else {
                    other.0.lemma_view_equal_symmetric(&self.0);
                    other.0.lemma_serialization_is_not_a_prefix_of(&self.0);
                    assert(false);
                }
            }
            assert(false);
        }
}
}

} // verus!
