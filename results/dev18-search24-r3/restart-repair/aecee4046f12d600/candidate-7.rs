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
            // Base case: n = 0, so we want to show spec.entails(p(0).leads_to(p(0)))
            // This is trivially true because any predicate implies itself.
            // We need to prove: valid(p(0).implies(p(0)))
            let temp_pred_implies = p(0).implies(p(0));
            assert(valid(temp_pred_implies)) by {
                reveal(TempPred::implies);
                assert forall |ex: Execution<T>| #[trigger] temp_pred_implies.satisfied_by(ex) by {
                    reveal(TempPred::satisfied_by);
                    assert(p(0).satisfied_by(ex) ==> p(0).satisfied_by(ex));
                }
            }
            // Now we must show spec.entails(p(0).leads_to(p(0)))
            // which means valid(p(0).implies(eventually(p(0))))
            let temp_pred_leads_to = p(0).leads_to(p(0));
            assert(valid(temp_pred_leads_to)) by {
                reveal(TempPred::leads_to);
                assert forall |ex: Execution<T>| #[trigger] temp_pred_leads_to.satisfied_by(ex) by {
                    reveal(TempPred::satisfied_by);
                    // We need to show: eventually(p(0)) is satisfied by ex
                    // i.e., exists i: nat, p(0).satisfied_by(ex.suffix(i))
                    // Since p(0) is satisfied by ex.suffix(0), we can take i = 0
                    assert(ex.suffix(0).satisfied_by(ex) == p(0).satisfied_by(ex));
                    assert(ex.suffix(0).satisfied_by(ex) == p(0).satisfied_by(ex));
                    assert(ex.suffix(0).satisfied_by(ex) == p(0).satisfied_by(ex));
                    assert(p(0).satisfied_by(ex));
                    assert(exists |i: nat| #[trigger] p(0).satisfied_by(ex.suffix(i)));
                }
            }
            assert(spec.entails(p(0).leads_to(p(0))));
        } else {
            // Inductive step: n > 0, use the given precondition
            assert(spec.entails(p(n).leads_to(p((n - 1) as usize))));
            leads_to_rank_step_one_usize_help(spec, p, n);
        }
    }
}
}
