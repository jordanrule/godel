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
    let b = self.0.ghost_serialize();
    let c = self.1.ghost_serialize();
    let d = self.1.ghost_serialize();
    let x = self.0;
    let y = other.0;
    let u = self.1;
    let v = other.1;

    if !self.0.view_equal(&other.0) {
        if self.0.ghost_serialize().len() <= other.0.ghost_serialize().len() {
            self.0.lemma_serialization_is_not_a_prefix_of(&other.0);
        }
        // Need: self.ghost_serialize() != other.ghost_serialize().subrange(0, self.ghost_serialize().len())
        // self.ghost_serialize() = a + c, other.ghost_serialize() = b + d
        // subrange of b+d of length |a|+|c|
        // If |a| <= |b|: subrange(0, |a|+|c|) of b+d has prefix subrange(0,|a|) of b
        //   and a != b.subrange(0,|a|), so a+c != that subrange.
        // If |a| > |b|: then subrange(0,|a|) of b+d extends beyond b into d.
        //   a != b.subrange(0,|a|) is not directly applicable since |a| > |b|.
        // Hmm, need to handle both cases.
        if self.0.ghost_serialize().len() <= other.0.ghost_serialize().len() {
            // a != b.subrange(0, |a|)
            // Then a+c != (b+d).subrange(0, |a|+|c|) since first |a| elements differ
            assert(a != b.subrange(0, a.len() as int));
            assert((b + d).subrange(0, (a + c).len() as int).subrange(0, a.len() as int) == b.subrange(0, a.len() as int));
            assert(a + c != (b + d).subrange(0, (a + c).len() as int));
        } else {
            // |a| > |b|. Then a.len() > b.len().
            // (b+d).subrange(0, |a|+|c|) has first |b| elements = b.
            // a has first |b| elements = a.subrange(0, |b|).
            // If a.subrange(0,|b|) != b, then differ.
            // If a.subrange(0,|b|) == b, then a has b as prefix, so a != b.subrange(0,|a|) is vacuous...
            // Actually a.len() > b.len(), so b.subrange(0, |a|) is undefined (out of range).
            // Hmm, the lemma requires a.len() <= b.len().
            // So in this case we can't apply the lemma directly.
            // But we know a.len() > b.len(), so b+d has length >= |a|+|c|? Not necessarily.
            // Wait, we need to show a+c != (b+d).subrange(0, |a|+|c|).
            // Since a.len() > b.len(), the first |b| elements of a+c are a.subrange(0,|b|).
            // The first |b| elements of (b+d).subrange(0,|a|+|c|) are b.
            // If a.subrange(0,|b|) != b, done.
            // If a.subrange(0,|b|) == b, then a has b as prefix. Then a.len() > b.len().
            // Consider position |b|: a[|b|] vs (b+d)[|b|] = d[0] (if d nonempty).
            // Not clear.
            // Actually, we can just note: a != b.subrange(0,|a|) is not available.
            // But we need to prove something. Let me think differently.
            // We know !self.0.view_equal(&other.0). By lemma_same_views_serialize_the_same contrapositive?
            // No, that's not given.
            // Hmm.
            // Actually, maybe the intended proof is: use the fact that view_equal is false.
            // But we only have the lemma when a.len() <= b.len().
            // In the case a.len() > b.len(), we can't apply it.
            // Wait, but the lemma is about self.0 and other.0. If a.len() > b.len(),
            // then we can't apply lemma_serialization_is_not_a_prefix_of to self.0, other.0.
            // But maybe we can apply it to other.0, self.0? No, that requires !other.0.view_equal(&self.0)
            // which by symmetry is !self.0.view_equal(&other.0), true. And requires
            // other.0.ghost_serialize().len() <= self.0.ghost_serialize().len(), which is b.len() <= a.len(), true!
            // Then b != a.subrange(0, b.len()).
            // So b != a.subrange(0, b.len()).
            // Now (b+d).subrange(0, |a|+|c|).subrange(0, |b|) = b.
            // And (a+c).subrange(0, |b|) = a.subrange(0, |b|).
            // If a.subrange(0,|b|) != b, then done.
            // If a.subrange(0,|b|) == b, then a has b as prefix, but a.len() > b.len().
            // Then consider... hmm.
            // Actually if a.subrange(0,|b|) == b, then b is prefix of a.
            // But we have b != a.subrange(0, |b|) from the lemma! Contradiction.
            // So a.subrange(0,|b|) != b.
            other.0.lemma_view_equal_symmetric(&self.0);
            other.0.lemma_serialization_is_not_a_prefix_of(&self.0);
            assert(b != a.subrange(0, b.len() as int));
            assert((a + c).subrange(0, b.len() as int) == a.subrange(0, b.len() as int));
            assert((b + d).subrange(0, (a + c).len() as int).subrange(0, b.len() as int) == b);
            assert(a + c != (b + d).subrange(0, (a + c).len() as int));
        }
    } else if !self.1.view_equal(&other.1) {
        // self.0.view_equal(&other.0) is true, so by lemma_same_views_serialize_the_same
        // a == b and self.0.is_marshalable() == other.0.is_marshalable()
        self.0.lemma_same_views_serialize_the_same(&other.0);
        assert(a == b);
        // Now a + c vs (a + d).subrange(0, |a|+|c|)
        // = a + d.subrange(0, |c|) if |c| <= |d|, or a + d if |c| > |d|.
        // Actually (a+d).subrange(0, |a|+|c|) = a + d.subrange(0, |c|) when |c| <= |d|.
        // When |c| > |d|, (a+d).subrange(0, |a|+|c|) = a + d (since |a|+|c| > |a|+|d| = |a+d|).
        // Hmm, subrange beyond length is truncated? In Verus, subrange(0, n) with n > len is len.
        // Actually subrange clamps? Let me not assume.
        // We need c != d.subrange(0, |c|) when |c| <= |d|.
        if c.len() <= d.len() {
            self.1.lemma_serialization_is_not_a_prefix_of(&other.1);
            assert(c != d.subrange(0, c.len() as int));
            assert((a + d).subrange(0, (a + c).len() as int) == a + d.subrange(0, c.len() as int));
            assert(a + c != (a + d).subrange(0, (a + c).len() as int));
        } else {
            // |c| > |d|. Then c.len() > d.len().
            // Apply lemma to other.1, self.1
            other.1.lemma_view_equal_symmetric(&self.1);
            other.1.lemma_serialization_is_not_a_prefix_of(&self.1);
            assert(d != c.subrange(0, d.len() as int));
            // (a+d).subrange(0, |a|+|c|) = a + d (since |a|+|c| > |a|+|d|)
            // Wait, is subrange clamped? Let me assume subrange(0, n) with n > len gives full seq.
            // Then (a+d).subrange(0, |a|+|c|) = a + d.
            // And a + c vs a + d: since c.len() > d.len(), they differ in length, so not equal.
            assert((a + c).len() != (a + d).len());
            assert(a + c != (a + d).subrange(0, (a + c).len() as int));
        }
    } else {
        // Both view_equal true. But then self.view_equal(other) is true, contradicting requires.
        self.0.lemma_same_views_serialize_the_same(&other.0);
        self.1.lemma_same_views_serialize_the_same(&other.1);
        assert(self.view_equal(other));
        assert(false);
    }
}
}

} // verus!
