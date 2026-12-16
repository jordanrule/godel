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
assert(0 <= n <= o.len());
assert(o.subrange(0, n) == o.take(n));
if s == o.subrange(0, n) {
    assert(s == o.take(n));

    let a = self.0.ghost_serialize();
    let b = self.1.ghost_serialize();
    let c = other.0.ghost_serialize();
    let d = other.1.ghost_serialize();
    let la = a.len() as int;
    let lb = b.len() as int;
    let lc = c.len() as int;
    let ld = d.len() as int;

    assert(s == a + b);
    assert(o == c + d);
    assert(n == la + lb);
    assert(o.len() == lc + ld);

    assert forall|i: int| 0 <= i < n implies s[i] == o[i] by {
        vstd::seq_lib::lemma_seq_take_index(o, n, i);
    }

    if la <= lc {
        vstd::seq_lib::lemma_seq_take_len(c, la);
        assert forall|i: int| 0 <= i < la implies a[i] == c.take(la)[i] by {
            assert(0 <= i < n);
            assert(s[i] == o[i]);
            assert(s[i] == a[i]);
            assert(o[i] == c[i]);
            vstd::seq_lib::lemma_seq_take_index(c, la, i);
        }
        assert(a =~= c.take(la));

        if !self.0.view_equal(&other.0) {
            self.0.lemma_serialization_is_not_a_prefix_of(&other.0);
            assert(c.subrange(0, la) == c.take(la));
            assert(false);
        }
        assert(self.0.view_equal(&other.0));
    } else {
        vstd::seq_lib::lemma_seq_take_len(a, lc);
        assert forall|i: int| 0 <= i < lc implies c[i] == a.take(lc)[i] by {
            assert(0 <= i < n);
            assert(s[i] == o[i]);
            assert(s[i] == a[i]);
            assert(o[i] == c[i]);
            vstd::seq_lib::lemma_seq_take_index(a, lc, i);
        }
        assert(c =~= a.take(lc));

        if !self.0.view_equal(&other.0) {
            self.0.lemma_view_equal_symmetric(&other.0);
            assert(!other.0.view_equal(&self.0));
            other.0.lemma_serialization_is_not_a_prefix_of(&self.0);
            assert(a.subrange(0, lc) == a.take(lc));
            assert(false);
        }
        assert(self.0.view_equal(&other.0));
    }

    self.0.lemma_same_views_serialize_the_same(&other.0);
    assert(a == c);
    assert(la == lc);
    assert(lb <= ld);

    vstd::seq_lib::lemma_seq_take_len(d, lb);
    assert forall|i: int| 0 <= i < lb implies b[i] == d.take(lb)[i] by {
        let j = la + i;
        assert(0 <= j < n);
        assert(s[j] == o[j]);
        assert(s[j] == b[i]);
        assert(o[j] == d[i]);
        vstd::seq_lib::lemma_seq_take_index(d, lb, i);
    }
    assert(b =~= d.take(lb));

    if !self.1.view_equal(&other.1) {
        self.1.lemma_serialization_is_not_a_prefix_of(&other.1);
        assert(d.subrange(0, lb) == d.take(lb));
        assert(false);
    }
    assert(self.1.view_equal(&other.1));

    assert(self.view_equal(other));
    assert(false);
}
}
}

} // verus!
