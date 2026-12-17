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

    let ghost old_map: Map<K, ID> = self.m@;
    let ghost old_keys: Seq<K> = self.keys@;
    let ghost old_vals: Seq<ID> = self.vals@;
    match self.find_key(&k) {
        Some(i) => {
            self.vals.set(i, v);
            let ghost m_ghost: Map<K, ID> = old_map.insert(k, v);
            self.m = Ghost(m_ghost);
            proof {
                godel_subgoal_0::<K>(
                    old_keys,
                    old_vals,
                    old_map,
                    i as int,
                    k,
                    v,
                );
                assert(self.m@ == old_map.insert(k, v));
                assert(old(self)@ == old_map);
                assert(self.keys.valid());
                assert(self.keys@.len() == self.vals.len());
                assert(self.m@.dom().finite());
                assert(self.m@.dom() == self.keys@.to_set());
                assert forall|j: int| 0 <= j < self.keys@.len() implies
                    #[trigger] (self.m@[self.keys@.index(j)]) == self.vals@.index(j)
                by {
                    assert(old_keys[j] == self.keys@[j]);
                    assert(self.vals@[j] == old_vals.update(i as int, v)[j]);
                    assert(self.m@[self.keys@[j]] == old_map.insert(k, v)[old_keys[j]]);
                };
                assert(self.map_valid());
                assert(self.valid());
                assert(self@ == old_map.insert(k, v));
                assert forall|lo, hi| self.gap(lo, hi) <==> old(self).gap(lo, hi)
                    && !(lo.lt_spec(KeyIterator::new_spec(k))
                        && KeyIterator::new_spec(k).lt_spec(hi))
                by {
                    godel_subgoal_2::<K>(old_map, k, v, lo, hi);
                    assert(self.gap(lo, hi) <==>
                        (forall|ki: KeyIterator<K>|
                            lo.lt_spec(ki) && ki.lt_spec(hi) ==>
                                !(#[trigger] old_map.insert(k, v).contains_key(*ki.get()))));
                    assert(old(self).gap(lo, hi) <==>
                        (forall|ki: KeyIterator<K>|
                            lo.lt_spec(ki) && ki.lt_spec(hi) ==>
                                !(#[trigger] old_map.contains_key(*ki.get()))));
                };
            }
        },
        None => {
            let index = self.keys.insert(k.clone());
            self.vals.insert(index, v);
            let ghost m_ghost: Map<K, ID> = old_map.insert(k, v);
            self.m = Ghost(m_ghost);
            proof {
                assert(!old_map.contains_key(k));
                assert(!old_keys.contains(k));
                godel_subgoal_1::<K>(
                    old_keys,
                    old_vals,
                    old_map,
                    index as int,
                    k,
                    v,
                );
                assert(self.m@ == old_map.insert(k, v));
                assert(old(self)@ == old_map);
                assert(self.keys.valid());
                assert(self.keys@.len() == self.vals.len());
                assert(self.m@.dom().finite());
                assert(self.m@.dom() == self.keys@.to_set());
                assert forall|j: int| 0 <= j < self.keys@.len() implies
                    #[trigger] (self.m@[self.keys@.index(j)]) == self.vals@.index(j)
                by {
                    assert(self.keys@ == old_keys.insert(index as int, k));
                    assert(self.vals@ == old_vals.insert(index as int, v));
                    assert(self.m@[self.keys@[j]] == old_map.insert(k, v)[old_keys.insert(index as int, k)[j]]);
                };
                assert(self.map_valid());
                assert(self.valid());
                assert(self@ == old_map.insert(k, v));
                assert forall|lo, hi| self.gap(lo, hi) <==> old(self).gap(lo, hi)
                    && !(lo.lt_spec(KeyIterator::new_spec(k))
                        && KeyIterator::new_spec(k).lt_spec(hi))
                by {
                    godel_subgoal_2::<K>(old_map, k, v, lo, hi);
                    assert(self.gap(lo, hi) <==>
                        (forall|ki: KeyIterator<K>|
                            lo.lt_spec(ki) && ki.lt_spec(hi) ==>
                                !(#[trigger] old_map.insert(k, v).contains_key(*ki.get()))));
                    assert(old(self).gap(lo, hi) <==>
                        (forall|ki: KeyIterator<K>|
                            lo.lt_spec(ki) && ki.lt_spec(hi) ==>
                                !(#[trigger] old_map.contains_key(*ki.get()))));
                };
            }
        },
    }

}
}

proof fn godel_subgoal_0<K: KeyTrait + VerusClone>(
    keys: Seq<K>,
    vals: Seq<ID>,
    m: Map<K, ID>,
    i: int,
    k: K,
    v: ID,
)
    requires
        sorted(keys),
        keys.no_duplicates(),
        m.dom().finite(),
        m.dom() == keys.to_set(),
        keys.len() == vals.len(),
        0 <= i < keys.len(),
        keys[i] == k,
        forall|j: int| 0 <= j < keys.len() ==> m[keys[j]] == vals[j],
    ensures
        sorted(keys),
        keys.no_duplicates(),
        m.insert(k, v).dom().finite(),
        m.insert(k, v).dom() == keys.to_set(),
        keys.len() == vals.update(i, v).len(),
        forall|j: int| 0 <= j < keys.len() ==> m.insert(k, v)[keys[j]] == vals.update(i, v)[j],
{
    assert(keys.to_set().contains(k));
    assert(m.dom().contains(k));

    assert(m.insert(k, v).dom().finite());

    assert forall|x: K| #[trigger] m.insert(k, v).dom().contains(x) <==> keys.to_set().contains(x) by {
        if x == k {
            assert(m.insert(k, v).dom().contains(k));
            assert(keys.to_set().contains(k));
        } else {
            assert(m.insert(k, v).dom().contains(x) <==> m.dom().contains(x));
            assert(m.dom().contains(x) <==> keys.to_set().contains(x));
        }
    };
    assert(m.insert(k, v).dom() =~= keys.to_set());

    assert(vals.update(i, v).len() == vals.len());

    assert forall|j: int| 0 <= j < keys.len() implies
        #[trigger] (m.insert(k, v)[keys[j]]) == vals.update(i, v)[j]
    by {
        if j == i {
            assert(keys[j] == k);
            assert(m.insert(k, v)[k] == v);
            assert(vals.update(i, v)[j] == v);
        } else {
            if j < i {
                assert(keys[j] != keys[i]);
            } else {
                assert(keys[i] != keys[j]);
            }
            assert(keys[j] != k);
            assert(keys.to_set().contains(keys[j]));
            assert(m.dom().contains(keys[j]));
            assert(m.insert(k, v)[keys[j]] == m[keys[j]]);
            assert(vals.update(i, v)[j] == vals[j]);
            assert(m[keys[j]] == vals[j]);
        }
    };
}

proof fn godel_subgoal_1<K: KeyTrait + VerusClone>(
    keys: Seq<K>,
    vals: Seq<ID>,
    m: Map<K, ID>,
    index: int,
    k: K,
    v: ID,
)
    requires
        sorted(keys),
        keys.no_duplicates(),
        m.dom().finite(),
        m.dom() == keys.to_set(),
        keys.len() == vals.len(),
        0 <= index <= keys.len(),
        !m.contains_key(k),
        !keys.contains(k),
        sorted(keys.insert(index, k)),
        keys.insert(index, k).no_duplicates(),
        forall|j: int| 0 <= j < keys.len() ==> m[keys[j]] == vals[j],
    ensures
        sorted(keys.insert(index, k)),
        keys.insert(index, k).no_duplicates(),
        m.insert(k, v).dom().finite(),
        m.insert(k, v).dom() == keys.insert(index, k).to_set(),
        keys.insert(index, k).len() == vals.insert(index, v).len(),
        forall|j: int| 0 <= j < keys.insert(index, k).len() ==>
            m.insert(k, v)[keys.insert(index, k)[j]] == vals.insert(index, v)[j],
{
    assert(sorted(keys.insert(index, k)));
    assert(keys.insert(index, k).no_duplicates());

    assert(m.insert(k, v).dom() =~= m.dom().insert(k));
    assert(m.insert(k, v).dom().finite());

    assert(keys.insert(index, k).len() == keys.len() + 1);
    assert(keys.insert(index, k)[index] == k);
    assert(keys.insert(index, k).contains(k));
    assert(keys.insert(index, k).to_set().contains(k));

    assert forall|x: K| #[trigger] m.insert(k, v).dom().contains(x)
        <==> keys.insert(index, k).to_set().contains(x)
    by {
        if x == k {
            assert(m.insert(k, v).dom().contains(k));
            assert(keys.insert(index, k).to_set().contains(k));
        } else {
            assert(m.insert(k, v).dom().contains(x) <==> m.dom().contains(x));
            assert(m.dom().contains(x) <==> keys.to_set().contains(x));

            if keys.to_set().contains(x) {
                assert(keys.contains(x));
                let j = choose|j: int| 0 <= j < keys.len() && keys[j] == x;
                if j < index {
                    assert(keys.insert(index, k)[j] == x);
                } else {
                    assert(keys.insert(index, k)[j + 1] == x);
                }
                assert(keys.insert(index, k).contains(x));
                assert(keys.insert(index, k).to_set().contains(x));
            } else {
                assert(!keys.contains(x));
                assert forall|j: int| 0 <= j < keys.insert(index, k).len() implies
                    keys.insert(index, k)[j] != x
                by {
                    if j == index {
                        assert(keys.insert(index, k)[j] == k);
                    } else if j < index {
                        assert(keys.insert(index, k)[j] == keys[j]);
                    } else {
                        assert(keys.insert(index, k)[j] == keys[j - 1]);
                    }
                };
                assert(!keys.insert(index, k).contains(x));
                assert(!keys.insert(index, k).to_set().contains(x));
            }
        }
    };
    assert(m.insert(k, v).dom() =~= keys.insert(index, k).to_set());

    assert(vals.insert(index, v).len() == vals.len() + 1);
    assert(keys.insert(index, k).len() == vals.insert(index, v).len());

    assert forall|j: int| 0 <= j < keys.insert(index, k).len() implies
        #[trigger] (m.insert(k, v)[keys.insert(index, k)[j]]) == vals.insert(index, v)[j]
    by {
        if j == index {
            assert(keys.insert(index, k)[j] == k);
            assert(vals.insert(index, v)[j] == v);
            assert(m.insert(k, v)[k] == v);
        } else if j < index {
            assert(keys.insert(index, k)[j] == keys[j]);
            assert(vals.insert(index, v)[j] == vals[j]);
            assert(keys[j] != k);
            assert(m.insert(k, v)[keys[j]] == m[keys[j]]);
            assert(m[keys[j]] == vals[j]);
        } else {
            let t: int = j - 1;
            assert(0 <= t < keys.len());
            assert(keys.insert(index, k)[j] == keys[t]);
            assert(vals.insert(index, v)[j] == vals[t]);
            assert(keys[t] != k);
            assert(m.insert(k, v)[keys[t]] == m[keys[t]]);
            assert(m[keys[t]] == vals[t]);
        }
    };
}

proof fn godel_subgoal_2<K: KeyTrait + VerusClone>(
    m: Map<K, ID>,
    k: K,
    v: ID,
    lo: KeyIterator<K>,
    hi: KeyIterator<K>,
)
    ensures
        (forall|ki: KeyIterator<K>| lo.lt_spec(ki) && ki.lt_spec(hi) ==> !m.insert(k, v).contains_key(*ki.get()))
            <==> (forall|ki: KeyIterator<K>| lo.lt_spec(ki) && ki.lt_spec(hi) ==> !m.contains_key(*ki.get()))
                && !(lo.lt_spec(KeyIterator::new_spec(k)) && KeyIterator::new_spec(k).lt_spec(hi)),
{
    let mid = KeyIterator::new_spec(k);
    assert(mid.k == Some(k));
    assert(*mid.get() == k);
    assert(m.insert(k, v).contains_key(k));
    assert(m.insert(k, v).dom() =~= m.dom().insert(k));

    if forall|ki: KeyIterator<K>|
        lo.lt_spec(ki) && ki.lt_spec(hi) ==> !m.insert(k, v).contains_key(*ki.get())
    {
        assert forall|ki: KeyIterator<K>|
            lo.lt_spec(ki) && ki.lt_spec(hi) implies !m.contains_key(*ki.get())
        by {
            if lo.lt_spec(ki) && ki.lt_spec(hi) {
                assert(!m.insert(k, v).contains_key(*ki.get()));
                assert(m.insert(k, v).contains_key(*ki.get())
                    <==> m.contains_key(*ki.get()) || *ki.get() == k);
            }
        };

        if lo.lt_spec(mid) && mid.lt_spec(hi) {
            assert(!m.insert(k, v).contains_key(*mid.get()));
            assert(m.insert(k, v).contains_key(*mid.get()));
            assert(false);
        }

        assert((forall|ki: KeyIterator<K>|
            lo.lt_spec(ki) && ki.lt_spec(hi) ==> !m.contains_key(*ki.get()))
            && !(lo.lt_spec(mid) && mid.lt_spec(hi)));
    }

    if forall|ki: KeyIterator<K>|
        lo.lt_spec(ki) && ki.lt_spec(hi) ==> !m.contains_key(*ki.get())
    {
        if !(lo.lt_spec(mid) && mid.lt_spec(hi)) {
            assert forall|ki: KeyIterator<K>|
                lo.lt_spec(ki) && ki.lt_spec(hi) implies !m.insert(k, v).contains_key(*ki.get())
            by {
                if lo.lt_spec(ki) && ki.lt_spec(hi) {
                    assert(!m.contains_key(*ki.get()));

                    if *ki.get() == k {
                        assert(!ki.k.is_None());
                        assert(ki == mid);
                        assert(lo.lt_spec(mid) && mid.lt_spec(hi));
                        assert(false);
                    }

                    assert(m.insert(k, v).contains_key(*ki.get())
                        <==> m.contains_key(*ki.get()) || *ki.get() == k);
                }
            };
        }
    }
}
} // verus!
