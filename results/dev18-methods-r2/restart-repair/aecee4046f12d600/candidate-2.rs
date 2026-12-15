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

pub proof fn leads_to_rank_step_one_usize<T>(spec: TempPred<T>, p: spec_fn(usize) -> TempPred<T>)
    requires
        forall |n: usize| #![trigger p(n)] (n > 0 ==> spec.entails(p(n).leads_to(p((n - 1) as usize)))),
    ensures
        forall |n: usize| #[trigger] spec.entails(p(n).leads_to(p(0))),
{
    assert forall |n: usize| #[trigger] spec.entails(p(n).leads_to(p(0))) by {
        if n == 0 {
            // Base case: p(0) leads_to p(0) trivially
            // We need to show that p(0).leads_to(p(0)) is entailed by spec.
            // This means we must show that for all executions ex, if spec.satisfied_by(ex),
            // then (p(0).leads_to(p(0))).satisfied_by(ex).
            // That is, for all executions ex, if spec.satisfied_by(ex),
            // then always(p(0).implies(eventually(p(0)))).satisfied_by(ex).
            // Which means: for all executions ex, if spec.satisfied_by(ex),
            // then forall i, p(0).satisfied_by(ex.suffix(i)) ==> exists j, p(0).satisfied_by(ex.suffix(i+j)).
            // Since p(0).satisfied_by(ex.suffix(i)) holds for all i (because p(0) is satisfied by ex.suffix(i) for all i),
            // we can choose j = 0, so that p(0).satisfied_by(ex.suffix(i+0)) = p(0).satisfied_by(ex.suffix(i)).
            // So the condition holds.
            // Let's unfold definitions:
            // leads_to(p(0), p(0)) := always(p(0).implies(eventually(p(0))))
            // implies(p(0), p(0)) := |ex| p(0).satisfied_by(ex) ==> p(0).satisfied_by(ex)
            // which is always true.
            // eventually(p(0)) := |ex| exists i, p(0).satisfied_by(ex.suffix(i))
            // always(implication) := |ex| forall i, implication.satisfied_by(ex.suffix(i))
            // The key is that eventually(p(0)) is true because we can always choose i=0.
            // So the implication is true, and thus leads_to is true.
            // But we still have to prove spec.entails(p(0).leads_to(p(0))).
            // This means: for any execution ex such that spec.satisfied_by(ex),
            // we have (p(0).leads_to(p(0))).satisfied_by(ex).
            // Let's consider an arbitrary execution ex such that spec.satisfied_by(ex).
            // We want to show (p(0).leads_to(p(0))).satisfied_by(ex).
            // This means: always((p(0).implies(eventually(p(0)))).satisfied_by(ex)).
            // Which means: forall i, (p(0).implies(eventually(p(0)))).satisfied_by(ex.suffix(i)).
            // For any i, we need to show (p(0).implies(eventually(p(0)))).satisfied_by(ex.suffix(i)).
            // That is: p(0).satisfied_by(ex.suffix(i)) ==> eventually(p(0)).satisfied_by(ex.suffix(i)).
            // Left side: p(0).satisfied_by(ex.suffix(i)) is true.
            // Right side: eventually(p(0)).satisfied_by(ex.suffix(i)) means exists j, p(0).satisfied_by(ex.suffix(i+j)).
            // Choose j = 0, then p(0).satisfied_by(ex.suffix(i+0)) = p(0).satisfied_by(ex.suffix(i)), which is true.
            // Thus the implication holds.
            // Therefore, (p(0).leads_to(p(0))).satisfied_by(ex) holds.
            // So spec.entails(p(0).leads_to(p(0))) holds.
            reveal(TempPred::<T>::leads_to);
            reveal(always);
            reveal(eventually);
            reveal(TempPred::<T>::implies);
            assert(valid(always(TempPred::new(|ex: Execution<T>| 
                p(0).satisfied_by(ex) ==> eventually(p(0)).satisfied_by(ex)))));
            assert(spec.entails(p(0).leads_to(p(0))));
        } else {
            // Inductive step: use the given hypothesis
            assert(n > 0);
            assert(spec.entails(p(n).leads_to(p((n - 1) as usize))));
            leads_to_rank_step_one_usize_help(spec, p, n);
        }
    }
}
}
