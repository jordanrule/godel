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
                proof {
                    assert(0 <= i < self.keys@.len());
                    assert(self.keys@[i as int] == k);
                    assert(self.keys@.to_set().contains(k));
                    assert(old(self).m@.dom() == old(self).keys@.to_set());
                    assert(old(self).m@.dom().contains(k));
                    assert(old(self).m@.contains_key(k));
                }
                self.vals.set(i, v);
                proof {
                    assert(self.keys@ == old(self).keys@);
                    assert(self.vals@ == old(self).vals@.update(i as int, v));
                    assert(self.keys@.len() == self.vals@.len());
                    assert(self.keys.valid());
                    assert(self.keys@.len() == self.vals.len());
                    assert(old(self).m@.insert(k, v) == old(self).m@);
                    assert(old(self).m@.insert(k, v).dom() == old(self).m@.dom());
                    assert(old(self).m@.insert(k, v).dom().finite());
                    assert(old(self).m@.insert(k, v).dom() == self.keys@.to_set());
                    assert forall|j: int|
                        0 <= j < self.keys@.len() implies old(self).m@.insert(k, v)[self.keys@[j]]
                            == self.vals@.index(j)
                    by {
                        assert(old(self).m@.dom().contains(self.keys@[j]));
                        if j == i as int {
                            assert(self.keys@[j] == k);
                            assert(old(self).m@.insert(k, v)[self.keys@[j]] == v);
                            assert(self.vals@.index(j) == v);
                        } else {
                            assert(self.keys@[j] != k);
                            assert(old(self).m@.insert(k, v)[self.keys@[j]]
                                == old(self).m@[self.keys@[j]]);
                            assert(old(self).m@[self.keys@[j]] == old(self).vals@.index(j));
                            assert(self.vals@.index(j) == old(self).vals@.index(j));
                        }
                    };
                }
                let ghost m_ghost: Map<K, ID> = old(self).m@.insert(k, v);
                self.m = Ghost(m_ghost);
                proof {
                    assert(self@ == old(self)@.insert(k, v));
                    assert(self.map_valid());
                    assert(self.valid());
                    assert forall|lo: KeyIterator<K>, hi: KeyIterator<K>|
                        self.gap(lo, hi) <==> old(self).gap(lo, hi) && !(lo.lt_spec(
                            KeyIterator::new_spec(k),
                        ) && KeyIterator::new_spec(k).lt_spec(hi))
                    by {
                        assert(self@ == old(self)@.insert(k, v));
                        assert(old(self).m@.dom().contains(k));
                        assert(old(self).m@.insert(k, v).dom() == old(self).m@.dom());
                        assert forall|ki: KeyIterator<K>|
                            lo.lt_spec(ki) && ki.lt_spec(hi) implies !self@.contains_key(*ki.get())
                                <==> !old(self)@.contains_key(*ki.get())
                        by {
                            assert(self@.dom().contains(*ki.get())
                                == old(self)@.dom().contains(*ki.get()));
                        };
                    };
                }
            },
            None => {
                proof {
                    assert(!old(self)@.contains_key(k));
                    assert(!old(self).m@.dom().contains(k));
                    assert(old(self).m@.dom() == old(self).keys@.to_set());
                    assert(!old(self).keys@.to_set().contains(k));
                    assert(!old(self).keys@.contains(k));
                }
                let index = self.keys.insert(k.clone());
                proof {
                    assert(self.keys.valid());
                    assert(self.keys@.len() == old(self).keys@.len() + 1);
                    assert(0 <= index < self.keys@.len());
                    assert(self.keys@ == old(self).keys@.insert(index as int, k));
                    assert(self.keys@.to_set() == old(self).keys@.to_set().insert(k));
                    assert(self.keys@.no_duplicates());
                    assert(sorted(self.keys@));
                }
                self.vals.insert(index, v);
                proof {
                    assert(self.vals@ == old(self).vals@.insert(index as int, v));
                    assert(self.keys@.len() == self.vals@.len());
                    assert(old(self).m@.insert(k, v).dom() == old(self).m@.dom().insert(k));
                    assert(old(self).m@.dom().insert(k).finite());
                    assert(old(self).m@.insert(k, v).dom().finite());
                    assert(old(self).m@.insert(k, v).dom() == self.keys@.to_set());
                    assert forall|j: int|
                        0 <= j < self.keys@.len() implies old(self).m@.insert(k, v)[self.keys@[j]]
                            == self.vals@.index(j)
                    by {
                        assert(old(self).m@.insert(k, v).dom().contains(self.keys@[j]));
                        if j == index as int {
                            assert(self.keys@[j] == k);
                            assert(old(self).m@.insert(k, v)[self.keys@[j]] == v);
                            assert(self.vals@.index(j) == v);
                        } else {
                            let t: int = if j < index as int { j } else { j - 1 };
                            assert(0 <= t < old(self).keys@.len());
                            assert(self.keys@[j] == old(self).keys@[t]);
                            assert(self.keys@[j] != k);
                            assert(old(self).m@.dom().contains(old(self).keys@[t]));
                            assert(old(self).m@[old(self).keys@[t]] == old(self).vals@.index(t));
                            assert(old(self).m@.insert(k, v)[self.keys@[j]]
                                == old(self).m@[old(self).keys@[t]]);
                            assert(self.vals@.index(j) == old(self).vals@.index(t));
                        }
                    };
                }
                let ghost m_ghost: Map<K, ID> = old(self).m@.insert(k, v);
                self.m = Ghost(m_ghost);
                proof {
                    assert(self@ == old(self)@.insert(k, v));
                    assert(self.map_valid());
                    assert(self.valid());
                    assert forall|lo: KeyIterator<K>, hi: KeyIterator<K>|
                        self.gap(lo, hi) <==> old(self).gap(lo, hi) && !(lo.lt_spec(
                            KeyIterator::new_spec(k),
                        ) && KeyIterator::new_spec(k).lt_spec(hi))
                    by {
                        assert(self@ == old(self)@.insert(k, v));
                        assert(old(self).m@.insert(k, v).dom().contains(k));
                        assert(old(self).m@.insert(k, v).contains_key(k));
                        assert forall|ki: KeyIterator<K>|
                            lo.lt_spec(ki) && ki.lt_spec(hi) implies !self@.contains_key(*ki.get())
                                <==> (!old(self)@.contains_key(*ki.get())
                                    && !(lo.lt_spec(KeyIterator::new_spec(k))
                                        && KeyIterator::new_spec(k).lt_spec(hi)))
                        by {
                            if self@.contains_key(*ki.get()) {
                                assert(self@.dom().contains(*ki.get()));
                                assert(old(self).m@.dom().insert(k).contains(*ki.get()));
                                if old(self).m@.dom().contains(*ki.get()) {
                                    assert(old(self)@.contains_key(*ki.get()));
                                } else {
                                    assert(*ki.get() == k);
                                    assert(!ki.k.is_None());
                                    assert(ki.k == Some(k));
                                    assert(ki == KeyIterator::new_spec(k));
                                    assert(lo.lt_spec(KeyIterator::new_spec(k))
                                        && KeyIterator::new_spec(k).lt_spec(hi));
                                }
                            }
                            if old(self)@.contains_key(*ki.get()) {
                                assert(old(self).m@.dom().contains(*ki.get()));
                                assert(self@.dom().contains(*ki.get()));
                                assert(self@.contains_key(*ki.get()));
                            }
                            if lo.lt_spec(KeyIterator::new_spec(k))
                                && KeyIterator::new_spec(k).lt_spec(hi)
                            {
                                assert(self@.contains_key(
                                    *KeyIterator::new_spec(k).get(),
                                ));
                                assert(*KeyIterator::new_spec(k).get() == k);
                            }
                        };
                    };
                }
            },
        }
    }
}

proof fn godel_subgoal_0<K: KeyTrait + VerusClone>(
    keys: Seq<K>,
    old_vals: Seq<ID>,
    old_m: Map<K, ID>,
    i: int,
    k: K,
    v: ID,
)
    requires
        sorted(keys) && keys.no_duplicates() && keys.len() == old_vals.len()
            && old_m.dom().finite() && old_m.dom() == keys.to_set()
            && (forall|j: int|
                0 <= j < keys.len() ==> old_m[keys[j]] == old_vals[j])
            && 0 <= i < keys.len() && keys[i] == k,
    ensures
        old_m.insert(k, v).dom().finite()
            && old_m.insert(k, v).dom() == keys.to_set()
            && (forall|j: int|
                0 <= j < keys.len() ==> old_m.insert(k, v)[keys[j]] == old_vals.update(i, v)[j]),
{
    assert(keys.to_set().contains(keys[i]));
    assert(keys.to_set().contains(k));
    assert(old_m.dom().contains(k));

    assert(old_m.insert(k, v).dom() == old_m.dom().insert(k));
    assert(old_m.dom().insert(k) == old_m.dom());
    assert(old_m.insert(k, v).dom() == keys.to_set());
    assert(old_m.dom().insert(k).finite());
    assert(old_m.insert(k, v).dom().finite());

    assert forall|j: int|
        0 <= j < keys.len() implies old_m.insert(k, v)[keys[j]] == old_vals.update(i, v)[j]
    by {
        assert(keys.to_set().contains(keys[j]));
        assert(old_m.dom().contains(keys[j]));
        if j == i {
            assert(keys[j] == k);
            assert(old_m.insert(k, v)[keys[j]] == v);
            assert(old_vals.update(i, v)[j] == v);
        } else {
            assert(keys[j] != keys[i]);
            assert(keys[j] != k);
            assert(old_m.insert(k, v)[keys[j]] == old_m[keys[j]]);
            assert(old_m[keys[j]] == old_vals[j]);
            assert(old_vals.update(i, v)[j] == old_vals[j]);
        }
    };
}

proof fn godel_subgoal_1<K: KeyTrait + VerusClone>(
    keys: Seq<K>,
    vals: Seq<ID>,
    old_m: Map<K, ID>,
    idx: int,
    k: K,
    v: ID,
)
    requires
        keys.len() == vals.len()
            && old_m.dom().finite()
            && old_m.dom() == keys.to_set()
            && (forall|j: int| 0 <= j < keys.len() ==> old_m[keys[j]] == vals[j])
            && !old_m.dom().contains(k)
            && 0 <= idx <= keys.len()
            && keys.insert(idx, k).no_duplicates(),
    ensures
        old_m.insert(k, v).dom().finite()
            && old_m.insert(k, v).dom() == keys.insert(idx, k).to_set()
            && (forall|j: int|
                0 <= j < keys.insert(idx, k).len() ==> old_m.insert(k, v)[keys.insert(idx, k)[j]]
                    == vals.insert(idx, v)[j]),
{
    let new_keys = keys.insert(idx, k);
    let new_vals = vals.insert(idx, v);
    let new_m = old_m.insert(k, v);

    assert(new_keys.len() == keys.len() + 1);
    assert(new_vals.len() == vals.len() + 1);
    assert(0 <= idx < new_keys.len());
    assert(new_keys[idx] == k);
    assert(new_vals[idx] == v);

    assert(new_m.dom() == old_m.dom().insert(k));
    assert(old_m.dom().insert(k).finite());
    assert(new_m.dom().finite());

    assert forall|x: K| new_keys.to_set().contains(x) <==> keys.to_set().insert(k).contains(x) by {
        if new_keys.to_set().contains(x) {
            assert(exists|i: int| 0 <= i < new_keys.len() && new_keys[i] == x);
            let i: int = choose|i: int| 0 <= i < new_keys.len() && new_keys[i] == x;
            if i == idx {
                assert(x == k);
                assert(keys.to_set().insert(k).contains(x));
            } else if i < idx {
                assert(new_keys[i] == keys[i]);
                assert(keys.to_set().contains(x));
                assert(keys.to_set().insert(k).contains(x));
            } else {
                assert(new_keys[i] == keys[i - 1]);
                assert(keys.to_set().contains(x));
                assert(keys.to_set().insert(k).contains(x));
            }
        }
        if keys.to_set().insert(k).contains(x) {
            if x == k {
                assert(new_keys[idx] == x);
                assert(new_keys.to_set().contains(x));
            } else {
                assert(keys.to_set().contains(x));
                assert(exists|i: int| 0 <= i < keys.len() && keys[i] == x);
                let i: int = choose|i: int| 0 <= i < keys.len() && keys[i] == x;
                if i < idx {
                    assert(new_keys[i] == x);
                    assert(0 <= i < new_keys.len());
                    assert(new_keys.to_set().contains(x));
                } else {
                    assert(new_keys[i + 1] == x);
                    assert(0 <= i + 1 < new_keys.len());
                    assert(new_keys.to_set().contains(x));
                }
            }
        }
    };
    assert(new_keys.to_set() =~= keys.to_set().insert(k));

    assert(new_m.dom() =~= new_keys.to_set());

    assert forall|j: int|
        0 <= j < new_keys.len() implies new_m[new_keys[j]] == new_vals[j]
    by {
        assert(new_m.dom().contains(new_keys[j]));
        if j == idx {
            assert(new_keys[j] == k);
            assert(new_m[k] == v);
            assert(new_vals[j] == v);
        } else {
            if j < idx {
                assert(new_keys[j] != new_keys[idx]);
            } else {
                assert(new_keys[idx] != new_keys[j]);
            }
            assert(new_keys[j] != k);

            let t: int = if j < idx { j } else { j - 1 };
            assert(0 <= t < keys.len());
            assert(new_keys[j] == keys[t]);
            assert(keys.to_set().contains(keys[t]));
            assert(old_m.dom().contains(keys[t]));
            assert(old_m[keys[t]] == vals[t]);
            assert(new_m[new_keys[j]] == old_m[keys[t]]);
            assert(new_vals[j] == vals[t]);
        }
    };
}

proof fn godel_subgoal_2<K: KeyTrait + VerusClone>(old_m: Map<K, ID>, k: K, v: ID)
    requires
        old_m.dom().contains(k),
    ensures
        forall|lo: KeyIterator<K>, hi: KeyIterator<K>|
            ((forall|ki: KeyIterator<K>|
                lo.lt_spec(ki) && ki.lt_spec(hi) ==> !old_m.insert(k, v).contains_key(*ki.get()))
                <==> ((forall|ki: KeyIterator<K>|
                    lo.lt_spec(ki) && ki.lt_spec(hi) ==> !old_m.contains_key(*ki.get())) && !(
                lo.lt_spec(KeyIterator::new_spec(k)) && KeyIterator::new_spec(k).lt_spec(hi)))),
{
    assert(old_m.insert(k, v).dom() == old_m.dom().insert(k));
    assert(old_m.dom().insert(k) == old_m.dom());
    assert(old_m.insert(k, v).dom() == old_m.dom());

    assert forall|lo: KeyIterator<K>, hi: KeyIterator<K>|
        ((forall|ki: KeyIterator<K>|
            lo.lt_spec(ki) && ki.lt_spec(hi) ==> !old_m.insert(k, v).contains_key(*ki.get()))
            <==> ((forall|ki: KeyIterator<K>|
                lo.lt_spec(ki) && ki.lt_spec(hi) ==> !old_m.contains_key(*ki.get())) && !(
            lo.lt_spec(KeyIterator::new_spec(k)) && KeyIterator::new_spec(k).lt_spec(hi))))
    by {
        assert forall|ki: KeyIterator<K>|
            lo.lt_spec(ki) && ki.lt_spec(hi) implies old_m.insert(k, v).contains_key(*ki.get())
                == old_m.contains_key(*ki.get())
        by {
            assert(old_m.insert(k, v).dom().contains(*ki.get()) == old_m.dom().contains(
                *ki.get(),
            ));
        };
    };
}

proof fn godel_subgoal_3<K: KeyTrait + VerusClone>(
    old_m: Map<K, ID>,
    k: K,
    v: ID,
)
    requires
        !old_m.dom().contains(k),
    ensures
        forall|lo: KeyIterator<K>, hi: KeyIterator<K>|
            ((forall|ki: KeyIterator<K>|
                lo.lt_spec(ki) && ki.lt_spec(hi) ==> !old_m.insert(k, v).contains_key(*ki.get()))
                <==> ((forall|ki: KeyIterator<K>|
                    lo.lt_spec(ki) && ki.lt_spec(hi) ==> !old_m.contains_key(*ki.get())) && !(
                lo.lt_spec(KeyIterator::new_spec(k)) && KeyIterator::new_spec(k).lt_spec(hi)))),
{
    assert(old_m.insert(k, v).dom() == old_m.dom().insert(k));
    assert(old_m.insert(k, v).dom().contains(k));
    assert(old_m.insert(k, v).contains_key(k));

    assert forall|lo: KeyIterator<K>, hi: KeyIterator<K>|
        ((forall|ki: KeyIterator<K>|
            lo.lt_spec(ki) && ki.lt_spec(hi) ==> !old_m.insert(k, v).contains_key(*ki.get()))
            <==> ((forall|ki: KeyIterator<K>|
                lo.lt_spec(ki) && ki.lt_spec(hi) ==> !old_m.contains_key(*ki.get())) && !(
            lo.lt_spec(KeyIterator::new_spec(k)) && KeyIterator::new_spec(k).lt_spec(hi))))
    by {
        if (forall|ki: KeyIterator<K>|
            lo.lt_spec(ki) && ki.lt_spec(hi) ==> !old_m.insert(k, v).contains_key(*ki.get()))
        {
            assert forall|ki: KeyIterator<K>|
                lo.lt_spec(ki) && ki.lt_spec(hi) implies !old_m.contains_key(*ki.get())
            by {
                if old_m.contains_key(*ki.get()) {
                    assert(old_m.dom().contains(*ki.get()));
                    assert(old_m.insert(k, v).dom().contains(*ki.get()));
                    assert(old_m.insert(k, v).contains_key(*ki.get()));
                    assert(false);
                }
            };

            if lo.lt_spec(KeyIterator::new_spec(k))
                && KeyIterator::new_spec(k).lt_spec(hi)
            {
                assert(!old_m.insert(k, v).contains_key(
                    *KeyIterator::new_spec(k).get(),
                ));
                assert(*KeyIterator::new_spec(k).get() == k);
                assert(false);
            }
        } else {
            if (forall|ki: KeyIterator<K>|
                lo.lt_spec(ki) && ki.lt_spec(hi) ==> !old_m.contains_key(*ki.get()))
                && !(lo.lt_spec(KeyIterator::new_spec(k))
                    && KeyIterator::new_spec(k).lt_spec(hi))
            {
                assert forall|ki: KeyIterator<K>|
                    lo.lt_spec(ki) && ki.lt_spec(hi) implies !old_m.insert(k, v).contains_key(
                        *ki.get(),
                    )
                by {
                    if old_m.insert(k, v).contains_key(*ki.get()) {
                        assert(old_m.insert(k, v).dom().contains(*ki.get()));
                        assert(old_m.dom().insert(k).contains(*ki.get()));
                        if old_m.dom().contains(*ki.get()) {
                            assert(old_m.contains_key(*ki.get()));
                            assert(false);
                        } else {
                            assert(*ki.get() == k);
                            assert(!ki.k.is_None());
                            assert(ki.k == Some(k));
                            assert(ki == KeyIterator::new_spec(k));
                            assert(false);
                        }
                    }
                };
                assert(false);
            }
        }
    };
}
} // verus!
