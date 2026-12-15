use vstd::prelude::*;

fn main() {}

verus!{

// File: defs.rs
pub struct Execution<T> {
    pub nat_to_state: spec_fn(nat) -> T,
}

impl<T> Execution<T> {

    pub open spec fn suffix(self, pos: nat) -> Self {
        Execution {
            nat_to_state: |i: nat| (self.nat_to_state)(i + pos),
        }
    }

}


#[verifier(reject_recursive_types(T))]
pub struct TempPred<T> {
    pub pred: spec_fn(Execution<T>) -> bool,
}

impl<T> TempPred<T> {

    pub open spec fn new(pred: spec_fn(Execution<T>) -> bool) -> Self {
        TempPred {
            pred: pred,
        }
    }

    pub open spec fn satisfied_by(self, execution: Execution<T>) -> bool {
        (self.pred)(execution)
    }

    pub open spec fn implies(self, other: Self) -> Self {
        TempPred::new(|ex: Execution<T>| self.satisfied_by(ex) ==> other.satisfied_by(ex))
    }

    pub open spec fn leads_to(self, other: Self) -> Self {
        always(self.implies(eventually(other)))
    }

    pub open spec fn entails(self, other: Self) -> bool {
        valid(self.implies(other))
    }

}


pub open spec fn always<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| forall |i: nat| #[trigger] temp_pred.satisfied_by(ex.suffix(i)))
}

pub open spec fn eventually<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| exists |i: nat| #[trigger] temp_pred.satisfied_by(ex.suffix(i)))
}

pub open spec fn valid<T>(temp_pred: TempPred<T>) -> bool {
    forall |ex: Execution<T>| temp_pred.satisfied_by(ex)
}


// File: rules.rs
	#[verifier::external_body]
proof fn leads_to_rank_step_one_usize_help<T>(spec: TempPred<T>, p: spec_fn(usize) -> TempPred<T>, n: usize)
    requires
        forall |n: usize| #![trigger p(n)] (n > 0 ==> spec.entails(p(n).leads_to(p((n - 1) as usize)))),
    ensures
        spec.entails(p(n).leads_to(p(0))),
	{
		unimplemented!()
	}

proof fn lemma_rank_ind<T>(spec: TempPred<T>, p: spec_fn(usize) -> TempPred<T>, n: usize)
    requires
        forall |m: usize| #![trigger p(m)] (m > 0 ==> spec.entails(p(m).leads_to(p((m - 1) as usize)))),
    ensures
        spec.entails(p(n).leads_to(p(0))),
    decreases n,
{
    if n > 0 {
        lemma_rank_ind(spec, p, (n - 1) as usize);
    }
    assert forall |ex: Execution<T>| #[trigger] p(n).leads_to(p(0)).satisfied_by(ex) by {
        assert forall |i: nat| #[trigger]
            p(n).implies(eventually(p(0))).satisfied_by(ex.suffix(i)) by {
            if p(n).satisfied_by(ex.suffix(i)) {
                if n == 0 {
                    assert(ex.suffix(i).suffix(0) =~= ex.suffix(i));
                    assert(p(0).satisfied_by(ex.suffix(i).suffix(0)));
                    assert(eventually(p(0)).satisfied_by(ex.suffix(i)));
                } else {
                    // instantiate the hypothesis at n
                    assert(spec.entails(p(n).leads_to(p((n - 1) as usize))));
                    let exi = ex.suffix(i);
                    assert(p(n).leads_to(p((n - 1) as usize)).satisfied_by(exi));
                    // instantiate always at j = 0
                    assert(exi.suffix(0) =~= exi);
                    assert(p(n).implies(eventually(p((n - 1) as usize))).satisfied_by(exi));
                    assert(eventually(p((n - 1) as usize)).satisfied_by(exi));
                    assert(exists |k: nat| #[trigger]
                        p((n - 1) as usize).satisfied_by(exi.suffix(k)));
                    let k = choose |k: nat| p((n - 1) as usize).satisfied_by(exi.suffix(k));
                    // compose suffixes
                    assert(ex.suffix(i).suffix(k) =~= ex.suffix((i + k) as nat));
                    let exik = ex.suffix((i + k) as nat);
                    assert(p((n - 1) as usize).satisfied_by(exik));
                    // apply the inductive hypothesis at exik
                    assert(spec.entails(p((n - 1) as usize).leads_to(p(0))));
                    assert(p((n - 1) as usize).leads_to(p(0)).satisfied_by(exik));
                    assert(exik.suffix(0) =~= exik);
                    assert(p((n - 1) as usize).implies(eventually(p(0))).satisfied_by(exik));
                    assert(eventually(p(0)).satisfied_by(exik));
                    assert(exists |s: nat| #[trigger] p(0).satisfied_by(exik.suffix(s)));
                    let s = choose |s: nat| p(0).satisfied_by(exik.suffix(s));
                    assert(exik.suffix(s) =~= ex.suffix(((i + k) + s) as nat));
                    assert(ex.suffix(i).suffix(k + s) =~= ex.suffix(((i + k) + s) as nat));
                    assert(p(0).satisfied_by(ex.suffix(i).suffix(k + s)));
                    assert(eventually(p(0)).satisfied_by(exi));
                }
            }
        }
    }
}

pub proof fn leads_to_rank_step_one_usize<T>(spec: TempPred<T>, p: spec_fn(usize) -> TempPred<T>)
    requires
        forall |n: usize| #![trigger p(n)] (n > 0 ==> spec.entails(p(n).leads_to(p((n - 1) as usize)))),
    ensures
        forall |n: usize| #[trigger] spec.entails(p(n).leads_to(p(0))),
{

    if n > 0 {
        lemma_rank_ind(spec, p, (n - 1) as usize);
    }
    assert forall |ex: Execution<T>| #[trigger] p(n).leads_to(p(0)).satisfied_by(ex) by {
        assert forall |i: nat| #[trigger]
            p(n).implies(eventually(p(0))).satisfied_by(ex.suffix(i)) by {
            if p(n).satisfied_by(ex.suffix(i)) {
                let exi = ex.suffix(i);
                assert forall |j: nat| (exi.suffix(0).nat_to_state)(j) == (exi.nat_to_state)(j) by {
                    assert((exi.suffix(0).nat_to_state)(j) == (exi.nat_to_state)(j + 0));
                };
                assert(exi.suffix(0) =~= exi);
                if n == 0 {
                    assert(p(0).satisfied_by(exi.suffix(0)));
                    assert(eventually(p(0)).satisfied_by(exi));
                } else {
                    // instantiate the hypothesis at n
                    assert(spec.entails(p(n).leads_to(p((n - 1) as usize))));
                    assert((spec.implies(p(n).leads_to(p((n - 1) as usize)))).satisfied_by(exi));
                    assert(p(n).leads_to(p((n - 1) as usize)).satisfied_by(exi));
                    // instantiate always at j = 0
                    assert(p(n).implies(eventually(p((n - 1) as usize))).satisfied_by(exi));
                    assert(eventually(p((n - 1) as usize)).satisfied_by(exi));
                    assert(exists |k: nat| #[trigger]
                        p((n - 1) as usize).satisfied_by(exi.suffix(k)));
                    let k = choose |k: nat| p((n - 1) as usize).satisfied_by(exi.suffix(k));
                    // compose suffixes
                    assert forall |j: nat| (exi.suffix(k).nat_to_state)(j)
                        == (ex.suffix((i + k) as nat).nat_to_state)(j) by {
                        assert((exi.suffix(k).nat_to_state)(j) == (ex.nat_to_state)(j + i + k));
                        assert((ex.suffix((i + k) as nat).nat_to_state)(j)
                            == (ex.nat_to_state)(j + (i + k) as nat));
                    };
                    assert(exi.suffix(k) =~= ex.suffix((i + k) as nat));
                    let exik = ex.suffix((i + k) as nat);
                    assert(p((n - 1) as usize).satisfied_by(exik));
                    // apply the inductive hypothesis at exik
                    assert(spec.entails(p((n - 1) as usize).leads_to(p(0))));
                    assert((spec.implies(p((n - 1) as usize).leads_to(p(0)))).satisfied_by(exik));
                    assert(p((n - 1) as usize).leads_to(p(0)).satisfied_by(exik));
                    assert(exik.suffix(0) =~= exik);
                    assert(p((n - 1) as usize).implies(eventually(p(0))).satisfied_by(exik));
                    assert(eventually(p(0)).satisfied_by(exik));
                    assert(exists |s: nat| #[trigger] p(0).satisfied_by(exik.suffix(s)));
                    let s = choose |s: nat| p(0).satisfied_by(exik.suffix(s));
                    assert forall |j: nat| (exik.suffix(s).nat_to_state)(j)
                        == (ex.suffix(((i + k) + s) as nat).nat_to_state)(j) by {
                        assert((exik.suffix(s).nat_to_state)(j)
                            == (ex.nat_to_state)(j + (i + k) + s));
                        assert((ex.suffix(((i + k) + s) as nat).nat_to_state)(j)
                            == (ex.nat_to_state)(j + ((i + k) + s) as nat));
                    };
                    assert(exik.suffix(s) =~= ex.suffix(((i + k) + s) as nat));
                    assert forall |j: nat| (exi.suffix(k + s).nat_to_state)(j)
                        == (ex.suffix(((i + k) + s) as nat).nat_to_state)(j) by {
                        assert((exi.suffix(k + s).nat_to_state)(j)
                            == (ex.nat_to_state)(j + i + (k + s)));
                        assert((ex.suffix(((i + k) + s) as nat).nat_to_state)(j)
                            == (ex.nat_to_state)(j + ((i + k) + s) as nat));
                    };
                    assert(ex.suffix(i).suffix(k + s) =~= ex.suffix(((i + k) + s) as nat));
                    assert(p(0).satisfied_by(exik.suffix(s)));
                    assert(p(0).satisfied_by(exi.suffix(k + s)));
                    assert(eventually(p(0)).satisfied_by(exi));
                }
            }
        }
    }

}
}
