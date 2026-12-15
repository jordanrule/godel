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
            // By definition, A leads_to B means always(A implies eventually(B))
            // So p(0) leads_to p(0) means always(p(0) implies eventually(p(0)))
            // Since eventually(p(0)) is true when we're at time 0, 
            // and p(0) is true at time 0, the implication holds.
            let temp_pred = p(0);
            let implies_pred = temp_pred.implies(temp_pred);
            let eventually_pred = eventually(temp_pred);
            let always_pred = always(implies_pred);
            
            // We want to prove: forall ex. always_pred.satisfied_by(ex)
            // Which means: forall ex. forall i. implies_pred.satisfied_by(ex.suffix(i))
            // Which means: forall ex. forall i. (temp_pred.satisfied_by(ex.suffix(i)) ==> eventually_pred.satisfied_by(ex.suffix(i)))
            
            assert forall |ex: Execution<T>| #[trigger] always_pred.satisfied_by(ex) by {
                assert forall |i: nat| #[trigger] implies_pred.satisfied_by(ex.suffix(i)) by {
                    let suffix_i = ex.suffix(i);
                    assert(temp_pred.satisfied_by(suffix_i) ==> eventually_pred.satisfied_by(suffix_i));
                    // The right side is true because eventually(p(0)) holds at time 0 (i=0) in any execution
                    // So the implication holds.
                }
            }
            assert(always_pred.satisfied_by(ex));
            assert(spec.entails(p(0).leads_to(p(0))));
        } else {
            // Inductive case: use the given precondition
            assert(n > 0);
            assert(spec.entails(p(n).leads_to(p((n - 1) as usize))));
            leads_to_rank_step_one_usize_help(spec, p, n);
            assert(spec.entails(p(n).leads_to(p(0))));
        }
    }
}
}
