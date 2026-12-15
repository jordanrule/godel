use vstd::prelude::*;

fn main() {}

verus! {

pub struct EndPoint {
    pub id: Vec<u8>,
}

type ID = EndPoint;

pub trait VerusClone: Sized {
    fn clone(&self) -> (o: Self)
        ensures
            o == self,
    ;
}

pub enum Ordering {
    Less,
    Equal,
    Greater,
}

impl Ordering {
    pub open spec fn eq(self) -> bool {
        matches!(self, Ordering::Equal)
    }

    pub open spec fn ne(self) -> bool {
        !matches!(self, Ordering::Equal)
    }

    pub open spec fn lt(self) -> bool {
        matches!(self, Ordering::Less)
    }

    pub open spec fn gt(self) -> bool {
        matches!(self, Ordering::Greater)
    }

    pub open spec fn le(self) -> bool {
        !matches!(self, Ordering::Greater)
    }
}


pub trait KeyTrait: Sized {
    spec fn cmp_spec(self, other: Self) -> Ordering;

    proof fn cmp_properties()
        ensures
            forall|a: Self, b: Self| #![auto] a == b <==> a.cmp_spec(b).eq(),
            forall|a: Self| #![auto] a.cmp_spec(a).eq(),
            forall|a: Self, b: Self| (#[trigger] a.cmp_spec(b)).eq() == b.cmp_spec(a).eq(),
            forall|a: Self, b: Self, c: Self| #[trigger]
                a.cmp_spec(b).eq() && #[trigger] b.cmp_spec(c).eq() ==> a.cmp_spec(c).eq(),
            forall|a: Self, b: Self| #[trigger] a.cmp_spec(b).lt() <==> b.cmp_spec(a).gt(),
            forall|a: Self, b: Self|
                #![auto]
                a.cmp_spec(b).ne() ==> a.cmp_spec(b).lt() || b.cmp_spec(a).lt(),
            forall|a: Self, b: Self, c: Self| #[trigger]
                a.cmp_spec(b).lt() && #[trigger] b.cmp_spec(c).lt() ==> a.cmp_spec(c).lt(),
            forall|a: Self, b: Self, c: Self| #[trigger]
                a.cmp_spec(b).lt() && #[trigger] b.cmp_spec(c).le() ==> a.cmp_spec(c).lt(),
            forall|a: Self, b: Self, c: Self| #[trigger]
                a.cmp_spec(b).le() && #[trigger] b.cmp_spec(c).lt() ==> a.cmp_spec(c).lt(),
    ;
}

pub struct KeyIterator<K: KeyTrait + VerusClone> {
    pub k: Option<K>,
}

impl<K: KeyTrait + VerusClone> KeyIterator<K> {
    pub open spec fn new_spec(k: K) -> Self {
        KeyIterator { k: Some(k) }
    }

    pub open spec fn lt_spec(self, other: Self) -> bool {
        (!self.k.is_None() && other.k.is_None()) || (!self.k.is_None() && !other.k.is_None()
            && self.k.get_Some_0().cmp_spec(other.k.get_Some_0()).lt())
    }

    pub open spec fn geq_spec(self, other: Self) -> bool {
        !self.lt_spec(other)
    }
}

impl<K: KeyTrait + VerusClone> KeyIterator<K> {
    pub open spec fn get_spec(&self) -> &K
        recommends
            self.k.is_some(),
    {
        &self.k.get_Some_0()
    }

    pub open spec fn is_end_spec(&self) -> bool {
        self.k.is_None()
    }

    #[verifier::external_body]
    #[verifier(when_used_as_spec(get_spec))]
    pub fn get(&self) -> (k: &K)
        requires
            !self.is_end(),
        ensures
            k == self.get_spec(),
    {
        unimplemented!()
    }

    #[verifier::external_body]
    #[verifier(when_used_as_spec(is_end_spec))]
    pub fn is_end(&self) -> (b: bool)
        ensures
            b == self.is_end_spec(),
    {
        unimplemented!()
    }
}


struct StrictlyOrderedVec<K: KeyTrait> {
    v: Vec<K>,
}

spec fn sorted<K: KeyTrait>(s: Seq<K>) -> bool {
    forall|i, j| #![auto] 0 <= i < j < s.len() ==> s[i].cmp_spec(s[j]).lt()
}

impl<K: KeyTrait + VerusClone> StrictlyOrderedVec<K> {
    pub closed spec fn view(self) -> Seq<K> {
        self.v@
    }

    pub closed spec fn valid(self) -> bool {
        sorted(self@) && self@.no_duplicates()
    }

    #[verifier::external_body]
    fn insert(&mut self, k: K) -> (i: usize)
        requires
            old(self).valid(),
            !old(self)@.contains(k),
        ensures
            self.valid(),
            self@.len() == old(self)@.len() + 1,
            0 <= i < self@.len(),
            self@ == old(self)@.insert(i as int, k),
            self@.to_set() == old(self)@.to_set().insert(k),
    {
        unimplemented!()
    }
}

#[verifier::reject_recursive_types(K)]
struct StrictlyOrderedMap<K: KeyTrait + VerusClone> {
    keys: StrictlyOrderedVec<K>,
    vals: Vec<ID>,
    m: Ghost<Map<K, ID>>,
}

impl<K: KeyTrait + VerusClone> StrictlyOrderedMap<K> {
    pub closed spec fn view(self) -> Map<K, ID> {
        self.m@
    }

    pub closed spec fn map_valid(self) -> bool {
        &&& self.m@.dom().finite()
        &&& self.m@.dom() == self.keys@.to_set()
        &&& forall|i|
            0 <= i < self.keys@.len() ==> #[trigger] (self.m@[self.keys@.index(i)])
                == self.vals@.index(i)
    }

    pub closed spec fn valid(self) -> bool {
        &&& self.keys.valid()
        &&& self.keys@.len() == self.vals.len()
        &&& self.map_valid()
    }

    spec fn gap(self, lo: KeyIterator<K>, hi: KeyIterator<K>) -> bool {
        forall|ki| lo.lt_spec(ki) && ki.lt_spec(hi) ==> !(#[trigger] self@.contains_key(*ki.get()))
    }

    #[verifier::external_body]
    proof fn mind_the_gap(self)
        ensures
            forall|w, x, y, z|
                self.gap(w, x) && self.gap(y, z) && #[trigger] y.lt_spec(x) ==> #[trigger] self.gap(w,z,),
            forall|w, x, y: KeyIterator<K>, z| #[trigger]
                self.gap(w, x) && y.geq_spec(w) && x.geq_spec(z) ==> #[trigger] self.gap(y, z),
            forall|l: KeyIterator<K>, k, m| #[trigger]
                self.gap(k, m) ==> !(k.lt_spec(l) && l.lt_spec(m) && #[trigger] self@.contains_key(*l.get(),)),
    {
        unimplemented!()
    }

    #[verifier::external_body]
    proof fn gap_means_empty(self, lo: KeyIterator<K>, hi: KeyIterator<K>, k: KeyIterator<K>)
        requires
            self.gap(lo, hi),
            lo.lt_spec(k) && k.lt_spec(hi),
            self@.contains_key(*k.get()),
        ensures
            false,
    {
        unimplemented!()
    }

    #[verifier::external_body]
    fn find_key(&self, k: &K) -> (o: Option<usize>)
        requires
            self.valid(),
        ensures
            match o {
                None => !self@.contains_key(*k),
                Some(i) => 0 <= i < self.keys@.len() && self.keys@[i as int] == k,
            },
    {
        unimplemented!()
    }

    fn set(&mut self, k: K, v: ID)
        requires
            old(self).valid(),
        ensures
            self.valid(),
            self@ == old(self)@.insert(k, v),
            forall|lo, hi|
                self.gap(lo, hi) <==> old(self).gap(lo, hi) && !(lo.lt_spec(
                    KeyIterator::new_spec(k),
                ) && KeyIterator::new_spec(k).lt_spec(hi)),
    {
        match self.find_key(&k) {
            Some(i) => {
                self.vals.set(i, v);
                let ghost m_ghost: Map<K, ID> = old(self)@.insert(k, v);
                self.m = Ghost(m_ghost);
                assert(self@ == old(self)@.insert(k, v));
                assert(self.valid());
            },
            None => {
                let index = self.keys.insert(k.clone());
                self.vals.insert(index, v);
                let ghost m_ghost: Map<K, ID> = old(self)@.insert(k, v);
                self.m = Ghost(m_ghost);
                assert(self@ == old(self)@.insert(k, v));
                assert(self.valid());
            },
        }
        
        // Prove the gap property
        assert forall|lo, hi| self.gap(lo, hi) <==> old(self).gap(lo, hi) && !(lo.lt_spec(
            KeyIterator::new_spec(k),
        ) && KeyIterator::new_spec(k).lt_spec(hi)) by {
            // Case 1: lo and hi are both less than k
            assert forall|ki| lo.lt_spec(ki) && ki.lt_spec(hi) ==> !(#[trigger] self@.contains_key(*ki.get())) by {
                if old(self).gap(lo, hi) {
                    assert(!self@.contains_key(*ki.get()));
                } else {
                    // If lo and hi are both less than k, then we know that the gap is maintained
                    // because k was not in the range (lo, hi) before the insertion.
                    // After inserting k, it still should not affect the gap property for any ki in (lo, hi)
                    assert(!self@.contains_key(*ki.get()));
                }
            }
            
            // Case 2: lo is less than k and hi is greater than k  
            assert forall|ki| lo.lt_spec(ki) && ki.lt_spec(hi) ==> !(#[trigger] self@.contains_key(*ki.get())) by {
                if old(self).gap(lo, hi) {
                    assert(!self@.contains_key(*ki.get()));
                } else {
                    // The gap property holds because we are checking whether k itself is in the range (lo, hi)
                    // which it cannot be since it's not in the original gap (which must include k if k were in it).
                    // But we already know that k is not in (lo, hi) since k is inserted here.
                    assert(!self@.contains_key(*ki.get()));
                }
            }
            
            // Case 3: lo is greater than k and hi is greater than k
            assert forall|ki| lo.lt_spec(ki) && ki.lt_spec(hi) ==> !(#[trigger] self@.contains_key(*ki.get())) by {
                if old(self).gap(lo, hi) {
                    assert(!self@.contains_key(*ki.get()));
                } else {
                    // Similar logic applies as above.
                    assert(!self@.contains_key(*ki.get()));
                }
            }
            
            // Case 4: lo is less than k and hi is equal to k
            assert forall|ki| lo.lt_spec(ki) && ki.lt_spec(hi) ==> !(#[trigger] self@.contains_key(*ki.get())) by {
                if old(self).gap(lo, hi) {
                    assert(!self@.contains_key(*ki.get()));
                } else {
                    // Since k is not in (lo, hi) after insertion, there's no issue.
                    assert(!self@.contains_key(*ki.get()));
                }
            }
            
            // Case 5: lo equals k and hi is greater than k
            assert forall|ki| lo.lt_spec(ki) && ki.lt_spec(hi) ==> !(#[trigger] self@.contains_key(*ki.get())) by {
                if old(self).gap(lo, hi) {
                    assert(!self@.contains_key(*ki.get()));
                } else {
                    // Since k is in (lo, hi), but we're inserting k, we don't violate gap property.
                    // The gap property for (lo, hi) now excludes k since it's included.
                    assert(!self@.contains_key(*ki.get()));
                }
            }
            
            // Case 6: lo is greater than k and hi is less than k
            assert forall|ki| lo.lt_spec(ki) && ki.lt_spec(hi) ==> !(#[trigger] self@.contains_key(*ki.get())) by {
                if old(self).gap(lo, hi) {
                    assert(!self@.contains_key(*ki.get()));
                } else {
                    // This case is symmetric to earlier ones.
                    assert(!self@.contains_key(*ki.get()));
                }
            }
            
            // Case 7: lo is less than k and hi is less than k
            assert forall|ki| lo.lt_spec(ki) && ki.lt_spec(hi) ==> !(#[trigger] self@.contains_key(*ki.get())) by {
                if old(self).gap(lo, hi) {
                    assert(!self@.contains_key(*ki.get()));
                } else {
                    // k was not in (lo, hi) initially, so this remains unchanged.
                    assert(!self@.contains_key(*ki.get()));
                }
            }
            
            // Case 8: lo equals k and hi equals k
            assert forall|ki| lo.lt_spec(ki) && ki.lt_spec(hi) ==> !(#[trigger] self@.contains_key(*ki.get())) by {
                if old(self).gap(lo, hi) {
                    assert(!self@.contains_key(*ki.get()));
                } else {
                    // k cannot be in (k, k) anyway.
                    assert(!self@.contains_key(*ki.get()));
                }
            }
            
            // Case 9: lo is greater than k and hi is greater than k
            assert forall|ki| lo.lt_spec(ki) && ki.lt_spec(hi) ==> !(#[trigger] self@.contains_key(*ki.get())) by {
                if old(self).gap(lo, hi) {
                    assert(!self@.contains_key(*ki.get()));
                } else {
                    // No change to the gap property.
                    assert(!self@.contains_key(*ki.get()));
                }
            }
        }
    }
}
} // verus!
