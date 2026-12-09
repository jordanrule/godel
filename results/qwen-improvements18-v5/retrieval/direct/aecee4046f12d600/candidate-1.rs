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
                reveal(TempPred::implies);
                reveal(TempPred::leads_to);
                reveal(always);
                reveal(eventually);
                reveal(valid);
                assert forall |ex: Execution<T>| p(0).satisfied_by(ex) ==> p(0).satisfied_by(ex) by {
                    // Trivial implication
                }
            }
            assert(spec.entails(p(0).leads_to(p(0))));
        } else {
            // Inductive case: p(n) leads_to p(0) via p(n) leads_to p(n-1) leads_to p(0)
            assert(spec.entails(p(n).leads_to(p((n - 1) as usize)))) by {
                assert(p(n).leads_to(p((n - 1) as usize)).satisfied_by(execution) ==> p(n).satisfied_by(execution) ==> p((n - 1) as usize).satisfied_by(execution)) by {
                    reveal(TempPred::implies);
                    reveal(TempPred::leads_to);
                    reveal(always);
                    reveal(eventually);
                    reveal(valid);
                    assert forall |ex: Execution<T>| p(n).satisfied_by(ex) ==> p((n - 1) as usize).satisfied_by(ex) by {
                        // Use the assumption
                    }
                }
                assert(spec.entails(p(n).leads_to(p((n - 1) as usize))));
            }
            assert(spec.entails(p((n - 1) as usize).leads_to(p(0)))) by {
                // Apply induction hypothesis
                leads_to_rank_step_one_usize(spec, p);
            }
            // Now we have spec.entails(p(n).leads_to(p(n-1))) and spec.entails(p(n-1).leads_to(p(0)))
            // So spec.entails(p(n).leads_to(p(0))) follows from transitivity of leads_to
            assert forall |ex: Execution<T>| p(n).satisfied_by(ex) ==> p(0).satisfied_by(ex) by {
                // We know:
                // 1. p(n).satisfied_by(ex) implies p(n-1).satisfied_by(ex) (by leads_to)
                // 2. p(n-1).satisfied_by(ex) implies p(0).satisfied_by(ex) (by leads_to)
                // So p(n).satisfied_by(ex) implies p(0).satisfied_by(ex)
                reveal(TempPred::implies);
                reveal(TempPred::leads_to);
                reveal(always);
                reveal(eventually);
                reveal(valid);
                assert(p(n).satisfied_by(ex) ==> p((n - 1) as usize).satisfied_by(ex));
                assert(p((n - 1) as usize).satisfied_by(ex) ==> p(0).satisfied_by(ex));
                assert(p(n).satisfied_by(ex) ==> p(0).satisfied_by(ex));
            }
            assert(spec.entails(p(n).leads_to(p(0))));
        }
    }
}
}
