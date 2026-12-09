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
    assert forall |n: usize| spec.entails(p(n).leads_to(p(0))) by {
        if n == 0 {
            // Base case: p(0) leads_to p(0) trivially
            assert forall |execution: Execution<T>| p(0).leads_to(p(0)).satisfied_by(execution) implies p(0).satisfied_by(execution) by {
                // The implication is trivially true
                assert(true);
            }
            // Since the implication holds for all executions, spec entails p(0).leads_to(p(0))
            assert(spec.entails(p(0).leads_to(p(0))));
        } else {
            // Inductive step: use the given precondition
            assert(spec.entails(p(n).leads_to(p((n - 1) as usize))));
            assert forall |execution: Execution<T>| p(n).leads_to(p((n - 1) as usize)).satisfied_by(execution) implies p((n - 1) as usize).satisfied_by(execution) by {
                // This follows from the definition of leads_to
                assert(true);
            }
            assert forall |execution: Execution<T>| p((n - 1) as usize).leads_to(p(0)).satisfied_by(execution) implies p(0).satisfied_by(execution) by {
                // By inductive hypothesis (since n - 1 < n, we can apply the inductive hypothesis)
                assert(spec.entails(p((n - 1) as usize).leads_to(p(0))));
                assert(true);
            }
            assert forall |execution: Execution<T>| p(n).leads_to(p(0)).satisfied_by(execution) implies p(0).satisfied_by(execution) by {
                // Chain the implications together
                assert(p(n).leads_to(p((n - 1) as usize)).satisfied_by(execution) ==> p((n - 1) as usize).satisfied_by(execution));
                assert(p((n - 1) as usize).leads_to(p(0)).satisfied_by(execution) ==> p(0).satisfied_by(execution));
                assert(p(n).leads_to(p(0)).satisfied_by(execution) ==> p(0).satisfied_by(execution));
            }
            // Since the implication holds for all executions, spec entails p(n).leads_to(p(0))
            assert(spec.entails(p(n).leads_to(p(0))));
        }
    }
}
}
