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
            assert(p(0).leads_to(p(0)).satisfied_by(execution) ==> p(0).satisfied_by(execution)) by {
                reveal(TempPred::new(|ex: Execution<T>| true));
                assert(p(0).leads_to(p(0)).satisfied_by(execution));
            }
            assert(spec.entails(p(0).leads_to(p(0))));
        } else {
            // Inductive step: use the given precondition
            let n_minus_one = (n - 1) as usize;
            assert(spec.entails(p(n).leads_to(p(n_minus_one)))) by {
                assert(p(n).leads_to(p(n_minus_one)).satisfied_by(execution) ==> p(n).satisfied_by(execution) ==> p(n_minus_one).satisfied_by(execution)) by {
                    reveal(TempPred::new(|ex: Execution<T>| forall|i: nat| ex.suffix(i).satisfied_by(p(n_minus_one))));
                }
                assert(p(n).leads_to(p(n_minus_one)).satisfied_by(execution));
            }
            assert(spec.entails(p(n_minus_one).leads_to(p(0)))) by {
                // Apply induction hypothesis
                assert(forall |i: usize| #[trigger] spec.entails(p(i).leads_to(p(0))));
                assert(spec.entails(p(n_minus_one).leads_to(p(0))));
            }
            assert(spec.entails(p(n).leads_to(p(0)))) by {
                // Transitivity: p(n) leads_to p(n-1) and p(n-1) leads_to p(0) implies p(n) leads_to p(0)
                assert(p(n).leads_to(p(0)).satisfied_by(execution) ==> p(n).satisfied_by(execution) ==> p(0).satisfied_by(execution)) by {
                    reveal(TempPred::new(|ex: Execution<T>| forall|i: nat| ex.suffix(i).satisfied_by(p(0))));
                }
                assert(p(n).leads_to(p(0)).satisfied_by(execution));
            }
        }
    }
}
}
