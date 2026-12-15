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
            // We need to prove that for all executions, p(0) leads_to p(0)
            // This means: always(p(0) implies eventually(p(0)))
            // Which is equivalent to: forall ex, forall i, p(0).satisfied_by(ex.suffix(i)) ==> exists j, p(0).satisfied_by(ex.suffix(i+j))
            // Since p(0) is satisfied by ex.suffix(i) whenever it's satisfied by ex, we can pick j=0.
            assert forall |ex: Execution<T>| #[trigger] p(0).leads_to(p(0)).satisfied_by(ex) by {
                // unfold leads_to
                reveal(TempPred::leads_to);
                // p(0).leads_to(p(0)) is true iff always(p(0) implies eventually(p(0)))
                assert forall |i: nat| #[trigger] p(0).satisfied_by(ex.suffix(i)) implies exists |j: nat| #[trigger] p(0).satisfied_by(ex.suffix(i + j)) by {
                    // Since we're looking at suffix(i) of ex, and p(0) is satisfied by ex.suffix(i) 
                    // (which means it's satisfied by ex at position i), 
                    // we just need to show that there exists j such that p(0) is satisfied by ex.suffix(i+j).
                    // Let j = 0. Then i+j = i, so ex.suffix(i+j) = ex.suffix(i), 
                    // and thus p(0).satisfied_by(ex.suffix(i+j)) is the same as p(0).satisfied_by(ex.suffix(i)).
                    let j = 0;
                    assert(p(0).satisfied_by(ex.suffix(i + j)));
                };
                // The antecedent is true for any i, so the implication holds.
                // So always(p(0) implies eventually(p(0))) is true.
                assert(p(0).leads_to(p(0)).satisfied_by(ex));
            };
            // Since the above holds for all executions, valid(p(0).leads_to(p(0))) is true.
            assert(valid(p(0).leads_to(p(0))));
            // Therefore spec.entails(p(0).leads_to(p(0))) is true.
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
