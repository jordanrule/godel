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

proof fn suffix_compose<T>(ex: Execution<T>, a: nat, b: nat)
    ensures
        ex.suffix(a).suffix(b) =~= ex.suffix((a + b) as nat),
{
    assert forall |x: nat| #[trigger]
        (ex.suffix(a).suffix(b).nat_to_state)(x)
        == (ex.suffix((a + b) as nat).nat_to_state)(x) by {
        assert((ex.suffix(a).suffix(b).nat_to_state)(x) == (ex.suffix(a).nat_to_state)(x + b));
        assert((ex.suffix(a).nat_to_state)(x + b) == (ex.nat_to_state)((x + b) + a));
        assert((ex.suffix((a + b) as nat).nat_to_state)(x) == (ex.nat_to_state)(x + (a + b)));
    }
    assert(ex.suffix(a).suffix(b) =~= ex.suffix((a + b) as nat));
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
            let exi = ex.suffix(i);
            if p(n).satisfied_by(exi) {
                if n == 0 {
                    suffix_compose(ex, i, 0);
                    assert(exi.suffix(0) =~= exi);
                    assert(p(0).satisfied_by(exi.suffix(0)));
                    assert(eventually(p(0)).satisfied_by(exi));
                } else {
                    // instantiate the hypothesis at n
                    assert(spec.entails(p(n).leads_to(p((n - 1) as usize))));
                    // unfold leads_to = always(implies) at exi, instantiating at each j
                    assert forall |j: nat| #[trigger]
                        p(n).implies(eventually(p((n - 1) as usize))).satisfied_by(exi.suffix(j)) by {
                        suffix_compose(ex, i, j);
                        let exij = ex.suffix((i + j) as nat);
                        assert(p(n).leads_to(p((n - 1) as usize)).satisfied_by(exij));
                        suffix_compose(ex, (i + j) as nat, 0);
                        assert(exij.suffix(0) =~= exij);
                        assert(p(n).implies(eventually(p((n - 1) as usize))).satisfied_by(exij));
                        assert(p(n).implies(eventually(p((n - 1) as usize))).satisfied_by(exi.suffix(j)));
                    }
                    assert(p(n).leads_to(p((n - 1) as usize)).satisfied_by(exi));
                    assert(eventually(p((n - 1) as usize)).satisfied_by(exi));
                    let k = choose |k: nat| p((n - 1) as usize).satisfied_by(exi.suffix(k));
                    // compose suffixes
                    suffix_compose(ex, i, k);
                    let exik = ex.suffix((i + k) as nat);
                    assert(p((n - 1) as usize).satisfied_by(exik));
                    // apply the inductive hypothesis at exik
                    assert(spec.entails(p((n - 1) as usize).leads_to(p(0))));
                    assert forall |j: nat| #[trigger]
                        p((n - 1) as usize).implies(eventually(p(0))).satisfied_by(exik.suffix(j)) by {
                        suffix_compose(ex, (i + k) as nat, j);
                        let exikj = ex.suffix(((i + k) + j) as nat);
                        assert(p((n - 1) as usize).leads_to(p(0)).satisfied_by(exikj));
                        suffix_compose(ex, ((i + k) + j) as nat, 0);
                        assert(exikj.suffix(0) =~= exikj);
                        assert(p((n - 1) as usize).implies(eventually(p(0))).satisfied_by(exikj));
                        assert(p((n - 1) as usize).implies(eventually(p(0))).satisfied_by(exik.suffix(j)));
                    }
                    assert(p((n - 1) as usize).leads_to(p(0)).satisfied_by(exik));
                    assert(eventually(p(0)).satisfied_by(exik));
                    let s = choose |s: nat| p(0).satisfied_by(exik.suffix(s));
                    suffix_compose(ex, (i + k) as nat, s);
                    assert(exik.suffix(s) =~= ex.suffix(((i + k) + s) as nat));
                    suffix_compose(ex, i, (k + s) as nat);
                    assert(ex.suffix(i).suffix((k + s) as nat) =~= ex.suffix(((i + k) + s) as nat));
                    assert(p(0).satisfied_by(ex.suffix(i).suffix((k + s) as nat)));
                    assert(p(0).satisfied_by(exi.suffix((k + s) as nat)));
                    assert(eventually(p(0)).satisfied_by(exi));
                }
            }
        }
    }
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
    assert forall |n: usize| #[trigger] spec.entails(p(n).leads_to(p(0))) by {
        lemma_rank_ind(spec, p, n);
    };
}
}
