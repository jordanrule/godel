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

proof fn leads_to_trans<T>(spec: TempPred<T>, a: TempPred<T>, b: TempPred<T>, c: TempPred<T>)
    requires
        spec.entails(a.leads_to(b)),
        spec.entails(b.leads_to(c)),
    ensures
        spec.entails(a.leads_to(c)),
{
    assert forall|ex: Execution<T>| #[trigger] (a.leads_to(c)).satisfied_by(ex) by {
        assert forall|i: nat| #[trigger] (a.implies(eventually(c))).satisfied_by(ex.suffix(i)) by {
            let exi = ex.suffix(i);
            if a.satisfied_by(exi) {
                assert((a.leads_to(b)).satisfied_by(ex));
                assert(eventually(b).satisfied_by(exi));
                let j = choose|j: nat| b.satisfied_by(exi.suffix(j));
                let exj = exi.suffix(j);
                assert(exj =~= ex.suffix(i + j));
                assert((b.leads_to(c)).satisfied_by(exj));
                assert(eventually(c).satisfied_by(exj));
                let k = choose|k: nat| c.satisfied_by(exj.suffix(k));
                assert(exj.suffix(k) =~= ex.suffix(i + j + k));
                assert(c.satisfied_by(ex.suffix(i + j + k)));
                assert(eventually(c).satisfied_by(exi));
            }
        }
    }
}

proof fn help<T>(spec: TempPred<T>, p: spec_fn(usize) -> TempPred<T>, n: usize)
    requires
        forall |n: usize| #![trigger p(n)] (n > 0 ==> spec.entails(p(n).leads_to(p((n - 1) as usize)))),
    ensures
        spec.entails(p(n).leads_to(p(0))),
    decreases n,
{
    if n == 0 {
        assert(spec.entails(p(0).leads_to(p(0)))) by {
            assert forall|ex: Execution<T>| #[trigger] (p(0).leads_to(p(0))).satisfied_by(ex) by {
                assert forall|i: nat| #[trigger] (p(0).implies(eventually(p(0)))).satisfied_by(ex.suffix(i)) by {
                    if p(0).satisfied_by(ex.suffix(i)) {
                        assert(ex.suffix(i).suffix(0) =~= ex.suffix(i));
                        assert(p(0).satisfied_by(ex.suffix(i).suffix(0)));
                        assert(eventually(p(0)).satisfied_by(ex.suffix(i)));
                    }
                }
            }
        }
    } else {
        assert(p(n).leads_to(p((n - 1) as usize)) =~= p(n).leads_to(p((n - 1) as usize)));
        assert(spec.entails(p(n).leads_to(p((n - 1) as usize))));
        help(spec, p, (n - 1) as usize);
        leads_to_trans::<T>(spec, p(n), p((n - 1) as usize), p(0));
    }
}

pub proof fn leads_to_rank_step_one_usize<T>(spec: TempPred<T>, p: spec_fn(usize) -> TempPred<T>)
    requires
        forall |n: usize| #![trigger p(n)] (n > 0 ==> spec.entails(p(n).leads_to(p((n - 1) as usize)))),
    ensures
        forall |n: usize| #[trigger] spec.entails(p(n).leads_to(p(0))),
{
    assert forall |n: usize| #[trigger] spec.entails(p(n).leads_to(p(0))) by {
        help::<T>(spec, p, n);
    }
}
}