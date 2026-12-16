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

proof fn lemma_set_existing_valid(
        old_keys: Seq<K>,
        new_keys: Seq<K>,
        old_vals: Seq<ID>,
        new_vals: Seq<ID>,
        old_m: Map<K, ID>,
        new_m: Map<K, ID>,
        k: K,
        v: ID,
        i: int,
    )
        requires
            old_keys.len() == old_vals.len(),
            old_keys.len() == new_keys.len(),
            old_keys.len() == new_vals.len(),
            old_m.dom().finite(),
            old_m.dom() == old_keys.to_set(),
            forall|j: int|
                0 <= j < old_keys.len() ==> #[trigger] old_m[old_keys[j]] == old_vals[j],
            0 <= i < old_keys.len(),
            old_keys[i] == k,
            new_keys == old_keys,
            new_vals == old_vals.update(i, v),
            new_m == old_m.insert(k, v),
        ensures
            new_m.dom().finite(),
            new_m.dom() == new_keys.to_set(),
            forall|j: int|
                0 <= j < new_keys.len() ==> #[trigger] new_m[new_keys[j]] == new_vals[j],
    {
        assert(new_m.dom() =~= old_m.dom().insert(k));
        assert(new_m.dom() == new_keys.to_set()) by {
            assert forall|x: K| new_m.dom().contains(x) <==> new_keys.to_set().contains(x) by {
                if x == k {
                    assert(new_keys.to_set().contains(k));
                } else {
                    assert(old_m.dom().contains(x) <==> old_keys.to_set().contains(x));
                }
            }
        }
        assert forall|j: int| 0 <= j < new_keys.len() implies #[trigger] new_m[new_keys[j]] == new_vals[j] by {
            let kk = new_keys[j];
            if j == i {
                assert(kk == k);
                assert(new_m[kk] == v);
                assert(new_vals[j] == v);
            } else {
                assert(kk != k) by {
                    assert(old_keys.no_duplicates());
                }
                assert(new_m[kk] == old_m[kk]);
                assert(new_vals[j] == old_vals[j]);
            }
        }
    }

    proof fn lemma_set_insert_valid(
        old_keys: Seq<K>,
        new_keys: Seq<K>,
        old_vals: Seq<ID>,
        new_vals: Seq<ID>,
        old_m: Map<K, ID>,
        new_m: Map<K, ID>,
        k: K,
        v: ID,
        i: int,
    )
        requires
            old_keys.len() == old_vals.len(),
            new_keys.len() == old_keys.len() + 1,
            new_vals.len() == new_keys.len(),
            new_keys == old_keys.insert(i, k),
            0 <= i < new_keys.len(),
            new_vals == old_vals.insert(i, v),
            old_m.dom().finite(),
            old_m.dom() == old_keys.to_set(),
            forall|j: int|
                0 <= j < old_keys.len() ==> #[trigger] old_m[old_keys[j]] == old_vals[j],
            !old_m.dom().contains(k),
            new_m == old_m.insert(k, v),
        ensures
            new_m.dom().finite(),
            new_m.dom() == new_keys.to_set(),
            forall|j: int|
                0 <= j < new_keys.len() ==> #[trigger] new_m[new_keys[j]] == new_vals[j],
    {
        assert(new_m.dom() =~= old_m.dom().insert(k));
        assert(new_keys.to_set() =~= old_keys.to_set().insert(k)) by {
            assert forall|x: K| new_keys.to_set().contains(x) <==> old_keys.to_set().insert(k).contains(x) by {
                if x == k {
                    assert(new_keys[i] == k);
                    assert(new_keys.to_set().contains(k));
                } else {
                    assert(new_keys.to_set().contains(x) <==> old_keys.to_set().contains(x)) by {
                        if new_keys.to_set().contains(x) {
                            let j = choose|j: int| 0 <= j < new_keys.len() && new_keys[j] == x;
                            if j < i {
                                assert(old_keys[j] == x);
                            } else if j > i {
                                assert(old_keys[j - 1] == x);
                            } else {
                                assert(x == k);
                            }
                        }
                        if old_keys.to_set().contains(x) {
                            let j = choose|j: int| 0 <= j < old_keys.len() && old_keys[j] == x;
                            if j < i {
                                assert(new_keys[j] == x);
                            } else {
                                assert(new_keys[j + 1] == x);
                            }
                        }
                    }
                }
            }
        }
        assert(new_m.dom() == new_keys.to_set());
        assert forall|j: int| 0 <= j < new_keys.len() implies #[trigger] new_m[new_keys[j]] == new_vals[j] by {
            let kk = new_keys[j];
            if j == i {
                assert(kk == k);
                assert(new_m[kk] == v);
                assert(new_vals[j] == v);
            } else if j < i {
                assert(kk == old_keys[j]);
                assert(kk != k) by {
                    assert(old_keys.no_duplicates());
                }
                assert(new_m[kk] == old_m[kk]);
                assert(new_vals[j] == old_vals[j]);
            } else {
                assert(kk == old_keys[j - 1]);
                assert(kk != k) by {
                    assert(old_keys.no_duplicates());
                }
                assert(new_m[kk] == old_m[kk]);
                assert(new_vals[j] == old_vals[j - 1]);
            }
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
        let ghost old_self = *self;
        match self.find_key(&k) {
            Some(i) => {
                self.vals.set(i, v);
                let ghost m_ghost: Map<K, ID> = old_self.m@.insert(k, v);
                self.m = Ghost(m_ghost);
                proof {
                    lemma_set_existing_valid(
                        old_self.keys@,
                        self.keys@,
                        old_self.vals@,
                        self.vals@,
                        old_self.m@,
                        self.m@,
                        k,
                        v,
                        i as int,
                    );
                    assert(self.keys@ == old_self.keys@);
                    assert(self.keys.valid());
                    assert(self.keys@.len() == self.vals.len());
                    assert(self.map_valid());
                    assert(self@ == old_self@.insert(k, v));
                    assert forall|lo, hi| self.gap(lo, hi) <==> old_self.gap(lo, hi) && !(lo.lt_spec(
                        KeyIterator::new_spec(k),
                    ) && KeyIterator::new_spec(k).lt_spec(hi)) by {
                        assert(self@.contains_key(*x) <==> old_self@.insert(k, v).contains_key(*x));
                    }
                }
            },
            None => {
                let index = self.keys.insert(k.clone());
                self.vals.insert(index, v);
                let ghost m_ghost: Map<K, ID> = old_self.m@.insert(k, v);
                self.m = Ghost(m_ghost);
                proof {
                    lemma_set_insert_valid(
                        old_self.keys@,
                        self.keys@,
                        old_self.vals@,
                        self.vals@,
                        old_self.m@,
                        self.m@,
                        k,
                        v,
                        index as int,
                    );
                    assert(self.keys.valid());
                    assert(self.keys@.len() == self.vals.len());
                    assert(self.map_valid());
                    assert(self@ == old_self@.insert(k, v));
                    assert forall|lo, hi| self.gap(lo, hi) <==> old_self.gap(lo, hi) && !(lo.lt_spec(
                        KeyIterator::new_spec(k),
                    ) && KeyIterator::new_spec(k).lt_spec(hi)) by {
                        assert(self@.contains_key(*x) <==> old_self@.insert(k, v).contains_key(*x));
                    }
                }
            },
        }
    }
}
} // verus!
