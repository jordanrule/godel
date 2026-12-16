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

proof fn godel_subgoal_0<K: KeyTrait + VerusClone>(
    old_m: Map<K, ID>,
    new_m: Map<K, ID>,
    k: K,
    v: ID,
    lo: KeyIterator<K>,
    hi: KeyIterator<K>,
)
    requires
        new_m == old_m.insert(k, v),
    ensures
        (forall|ki| lo.lt_spec(ki) && ki.lt_spec(hi) ==> !(#[trigger] new_m.contains_key(*ki.get())))
            <==> (forall|ki| lo.lt_spec(ki) && ki.lt_spec(hi) ==> !(#[trigger] old_m.contains_key(*ki.get())))
                && !(lo.lt_spec(KeyIterator::new_spec(k)) && KeyIterator::new_spec(k).lt_spec(hi)),
{
    let in_gap = lo.lt_spec(KeyIterator::new_spec(k)) && KeyIterator::new_spec(k).lt_spec(hi);
    if in_gap {
        // k lies strictly inside the gap, so the new map contains k at a point in the gap.
        assert(lo.lt_spec(KeyIterator::new_spec(k)));
        assert(KeyIterator::new_spec(k).lt_spec(hi));
        let ki = KeyIterator::new_spec(k);
        assert(ki.get() == &k);
        assert(new_m.contains_key(k));
        assert(!(forall|ki| lo.lt_spec(ki) && ki.lt_spec(hi) ==> !(#[trigger] new_m.contains_key(*ki.get()))));
    } else {
        // k is not strictly inside the gap; membership in the gap is unchanged.
        assert forall|ki: KeyIterator<K>|
            lo.lt_spec(ki) && ki.lt_spec(hi) implies !(#[trigger] new_m.contains_key(*ki.get()))
        by {
            if lo.lt_spec(ki) && ki.lt_spec(hi) {
                assert(*ki.get() != k) by {
                    if *ki.get() == k {
                        // then ki has the same key as new_spec(k); show contradiction with in_gap
                        assert(ki.k.is_some());
                        assert(KeyIterator::new_spec(k).k.is_some());
                        assert(ki.k.get_Some_0() == k);
                        assert(KeyIterator::new_spec(k).k.get_Some_0() == k);
                        assert(ki.lt_spec(KeyIterator::new_spec(k)) == false) by {
                            assert(!(ki.k.get_Some_0().cmp_spec(k).lt()));
                            assert(k.cmp_spec(k).eq());
                        };
                        assert(KeyIterator::new_spec(k).lt_spec(ki) == false) by {
                            assert(!(k.cmp_spec(ki.k.get_Some_0()).lt()));
                            assert(k.cmp_spec(k).eq());
                        };
                        // From lo.lt_spec(ki) and ki.lt_spec(hi), and equality of keys,
                        // derive lo.lt_spec(new_spec(k)) and new_spec(k).lt_spec(hi).
                        assert(lo.lt_spec(KeyIterator::new_spec(k))) by {
                            if lo.k.is_None() {
                                assert(lo.lt_spec(ki));
                            } else {
                                assert(lo.k.get_Some_0().cmp_spec(ki.k.get_Some_0()).lt());
                                assert(ki.k.get_Some_0() == k);
                                assert(lo.k.get_Some_0().cmp_spec(k).lt());
                            }
                        };
                        assert(KeyIterator::new_spec(k).lt_spec(hi)) by {
                            if hi.k.is_None() {
                                assert(ki.lt_spec(hi));
                            } else {
                                assert(ki.k.get_Some_0().cmp_spec(hi.k.get_Some_0()).lt());
                                assert(ki.k.get_Some_0() == k);
                                assert(k.cmp_spec(hi.k.get_Some_0()).lt());
                            }
                        };
                        assert(in_gap);
                    }
                };
                assert(!new_m.contains_key(*ki.get())) by {
                    if new_m.contains_key(*ki.get()) {
                        assert(old_m.contains_key(*ki.get())) by {
                            assert(new_m.dom().contains(*ki.get()));
                            assert(new_m.dom() == old_m.dom().insert(k));
                            if *ki.get() != k {
                                assert(old_m.dom().contains(*ki.get()));
                            }
                        };
                    }
                };
            }
        };
        assert forall|ki: KeyIterator<K>|
            lo.lt_spec(ki) && ki.lt_spec(hi) implies !(#[trigger] old_m.contains_key(*ki.get()))
        by {
            if lo.lt_spec(ki) && ki.lt_spec(hi) {
                assert(*ki.get() != k) by {
                    if *ki.get() == k {
                        assert(lo.lt_spec(KeyIterator::new_spec(k))) by {
                            if lo.k.is_None() {
                                assert(lo.lt_spec(ki));
                            } else {
                                assert(lo.k.get_Some_0().cmp_spec(ki.k.get_Some_0()).lt());
                                assert(ki.k.get_Some_0() == k);
                                assert(lo.k.get_Some_0().cmp_spec(k).lt());
                            }
                        };
                        assert(KeyIterator::new_spec(k).lt_spec(hi)) by {
                            if hi.k.is_None() {
                                assert(ki.lt_spec(hi));
                            } else {
                                assert(ki.k.get_Some_0().cmp_spec(hi.k.get_Some_0()).lt());
                                assert(ki.k.get_Some_0() == k);
                                assert(k.cmp_spec(hi.k.get_Some_0()).lt());
                            }
                        };
                        assert(in_gap);
                    }
                };
                if old_m.contains_key(*ki.get()) {
                    assert(new_m.contains_key(*ki.get())) by {
                        assert(new_m.dom() == old_m.dom().insert(k));
                        assert(new_m.dom().contains(*ki.get()));
                    };
                }
            }
        };
    }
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
                let ghost m_ghost: Map<K, ID> = arbitrary(); // TODO - replace with correct value
                self.m = Ghost(m_ghost);
            },
            None => {
                let index = self.keys.insert(k.clone());
                self.vals.insert(index, v);
                let ghost m_ghost: Map<K, ID> = arbitrary(); // TODO - replace with correct value
                self.m = Ghost(m_ghost);
            },
        }
    }
}
} // verus!
