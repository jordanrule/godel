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
            // Base case: p(0) leads_to p(0) is trivially true
            // We need to show that p(0).leads_to(p(0)) is valid
            // This means: always(p(0) => eventually(p(0)))
            // Which is equivalent to: forall ex, forall i, p(0).satisfied_by(ex.suffix(i)) ==> exists j, p(0).satisfied_by(ex.suffix(i+j))
            // The latter is trivially true since we can take j = 0.
            let ex: Execution<T>;
            assert forall |ex: Execution<T>| #[trigger] p(0).satisfied_by(ex) ==> exists |j: nat| #[trigger] p(0).satisfied_by(ex.suffix(j)) by {
                // If p(0) is satisfied by ex, then it's satisfied by ex.suffix(0), so we can take j=0.
                assert(p(0).satisfied_by(ex.suffix(0)));
            }
            // Now we need to show that for any execution ex, 
            // all suffixes of ex satisfy p(0) implies there exists a suffix of ex satisfying p(0)
            // This is vacuously true because the antecedent is always false unless p(0) is satisfied.
            // But actually we want to show: 
            // forall ex, always(p(0).satisfied_by(ex.suffix(i))) ==> eventually(p(0).satisfied_by(ex.suffix(i)))
            // which becomes:
            // forall ex, forall i, p(0).satisfied_by(ex.suffix(i)) ==> exists j, p(0).satisfied_by(ex.suffix(i+j))
            // This is true when we can choose j=0.
            assert(valid(always(p(0)).implies(eventually(p(0)))));
            // Therefore spec.entails(p(0).leads_to(p(0))) holds.
            assert(spec.entails(p(0).leads_to(p(0))));
        } else {
            // Inductive step: use the helper lemma
            leads_to_rank_step_one_usize_help(spec, p, n);
        }
    }
}
}
