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
            // Base case: p(0) leads to p(0) trivially
            // We need to show that p(0).leads_to(p(0)) holds.
            // By definition, `leads_to` means `always(self.implies(eventually(other)))`.
            // So we must show `always(p(0).implies(eventually(p(0))))`.
            // That is, for all executions `ex`, and all positions `i`, 
            // we have `p(0).satisfied_by(ex.suffix(i)) ==> eventually(p(0)).satisfied_by(ex.suffix(i))`.
            // The right side `eventually(p(0)).satisfied_by(ex.suffix(i))` means there exists `j` such that
            // `p(0).satisfied_by(ex.suffix(i+j))`.
            // Since we're looking at `ex.suffix(i)` where `i = 0`, it's just `ex`.
            // So we want: for all `ex`, for all `i`, `p(0).satisfied_by(ex.suffix(i)) ==> exists |j| p(0).satisfied_by(ex.suffix(i+j))`.
            // This is trivial because we can take `j = 0`.
            // Let's unfold definitions and prove it:
            let temp_pred_p0 = p(0);
            let implies_p0_p0 = temp_pred_p0.implies(temp_pred_p0);
            let eventually_p0 = eventually(temp_pred_p0);
            let leads_to_p0_p0 = always(implies_p0_p0);
            
            // Now we want to show that `valid(leads_to_p0_p0)` holds.
            // Which means: for all executions `ex`, `leads_to_p0_p0.satisfied_by(ex)` holds.
            // Which means: for all executions `ex`, for all `i`, `implies_p0_p0.satisfied_by(ex.suffix(i))` holds.
            // Which means: for all executions `ex`, for all `i`, 
            // `temp_pred_p0.satisfied_by(ex.suffix(i)) ==> eventually_p0.satisfied_by(ex.suffix(i))`.
            // Which means: for all executions `ex`, for all `i`, 
            // `p(0).satisfied_by(ex.suffix(i)) ==> exists |j| p(0).satisfied_by(ex.suffix(i+j))`.
            // This is true because we can choose `j = 0` for any `i`.
            assert forall |ex: Execution<T>| #[trigger] leads_to_p0_p0.satisfied_by(ex) by {
                assert forall |i: nat| #[trigger] implies_p0_p0.satisfied_by(ex.suffix(i)) by {
                    assert forall |i: nat| #[trigger] temp_pred_p0.satisfied_by(ex.suffix(i)) ==> eventually_p0.satisfied_by(ex.suffix(i)) by {
                        // For any i, we have ex.suffix(i) = ex.shift(i)
                        // Want to prove: p(0).satisfied_by(ex.shift(i)) ==> exists j, p(0).satisfied_by(ex.shift(i+j))
                        // Take j = 0, then i+j = i, so we get p(0).satisfied_by(ex.shift(i)), which is the antecedent.
                        assert(exists |j: nat| temp_pred_p0.satisfied_by(ex.suffix(i + j)));
                    }
                }
            }
            // Therefore, valid(leads_to_p0_p0) is true.
            assert(valid(leads_to_p0_p0));
            // So spec.entails(p(0).leads_to(p(0))) holds.
            assert(spec.entails(p(0).leads_to(p(0))));
        } else {
            // Inductive step: use the given precondition
            assert(n > 0);
            assert(spec.entails(p(n).leads_to(p((n - 1) as usize))));
            leads_to_rank_step_one_usize_help(spec, p, n);
        }
    }
}
}
