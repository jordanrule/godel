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
pub proof fn always_implies_to_leads_to<T>(spec: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires spec.entails(always(p.implies(q))),
    ensures spec.entails(p.leads_to(q)),
	{
		unimplemented!()
	}

	#[verifier::external_body]
pub proof fn leads_to_trans<T>(spec: TempPred<T>, p: TempPred<T>, q: TempPred<T>, r: TempPred<T>)
    requires
        spec.entails(p.leads_to(q)),
        spec.entails(q.leads_to(r)),
    ensures spec.entails(p.leads_to(r)),
	{
		unimplemented!()
	}

pub proof fn leads_to_weaken<T>(spec: TempPred<T>, p1: TempPred<T>, q1: TempPred<T>, p2: TempPred<T>, q2: TempPred<T>)
    requires
        spec.entails(always(p2.implies(p1))),
        spec.entails(always(q1.implies(q2))),
        spec.entails(p1.leads_to(q1)),
    ensures spec.entails(p2.leads_to(q2)),
{
    assert forall|ex: Execution<T>| #[trigger] p2.leads_to(q2).satisfied_by(ex) by {
        // We want to show that for any execution `ex`, if `p2.leads_to(q2)` is satisfied by `ex`,
        // then `p2.leads_to(q2)` is satisfied by `ex`.
        // That is, there exists an i such that q2.satisfied_by(ex.suffix(i)).

        // Let's reason about the structure of `p2.leads_to(q2)`.
        // By definition, `p2.leads_to(q2)` means `always(p2.implies(eventually(q2)))`.
        // So for all suffixes of `ex`, `p2.implies(eventually(q2))` holds.
        // This means for all `i`, if `p2.satisfied_by(ex.suffix(i))`, then `eventually(q2).satisfied_by(ex.suffix(i))`.
        // So for all `i`, if `p2.satisfied_by(ex.suffix(i))`, then there exists `j >= i` such that `q2.satisfied_by(ex.suffix(j))`.

        // Now we use the hypotheses:
        // 1. `spec.entails(always(p2.implies(p1)))` means for all executions `ex`, `always(p2.implies(p1)).satisfied_by(ex)`
        //    i.e., for all `i`, `p2.satisfied_by(ex.suffix(i))` implies `p1.satisfied_by(ex.suffix(i))`.

        // 2. `spec.entails(always(q1.implies(q2)))` means for all executions `ex`, `always(q1.implies(q2)).satisfied_by(ex)`
        //    i.e., for all `i`, `q1.satisfied_by(ex.suffix(i))` implies `q2.satisfied_by(ex.suffix(i))`.

        // 3. `spec.entails(p1.leads_to(q1))` means for all executions `ex`, `p1.leads_to(q1).satisfied_by(ex)`
        //    i.e., there exists `i` such that `q1.satisfied_by(ex.suffix(i))`.

        // So we know that for any execution `ex`, there exists `i` such that `q1.satisfied_by(ex.suffix(i))`.
        // Using hypothesis 2, we know that `q1.satisfied_by(ex.suffix(i))` implies `q2.satisfied_by(ex.suffix(i))`.
        // Therefore, for any execution `ex`, there exists `i` such that `q2.satisfied_by(ex.suffix(i))`.
        // This means `p2.leads_to(q2).satisfied_by(ex)`.

        // Now, we prove that `p2.leads_to(q2)` is satisfied by `ex`.
        // By definition, `p2.leads_to(q2)` is satisfied by `ex` if there exists `i` such that `q2.satisfied_by(ex.suffix(i))`.

        // From the third hypothesis, we know that `p1.leads_to(q1)` is satisfied by `ex`.
        // That means there exists `i` such that `q1.satisfied_by(ex.suffix(i))`.
        // From the second hypothesis, `q1.satisfied_by(ex.suffix(i))` implies `q2.satisfied_by(ex.suffix(i))`.
        // So there exists `i` such that `q2.satisfied_by(ex.suffix(i))`.
        // Therefore, `p2.leads_to(q2)` is satisfied by `ex`.
        let i = choose|i: nat| #[trigger] q1.satisfied_by(ex.suffix(i));
        assert(q1.satisfied_by(ex.suffix(i)));
        assert(q2.satisfied_by(ex.suffix(i))) by {
            // Apply the second hypothesis: `spec.entails(always(q1.implies(q2)))`
            // This means for all `j`, `q1.satisfied_by(ex.suffix(j))` implies `q2.satisfied_by(ex.suffix(j))`.
            // Since `q1.satisfied_by(ex.suffix(i))`, we have `q2.satisfied_by(ex.suffix(i))`.
            assert forall|j: nat| #[trigger] q1.satisfied_by(ex.suffix(j)) implies #[trigger] q2.satisfied_by(ex.suffix(j)) by {
                // This is the second hypothesis.
                assert(q1.satisfied_by(ex.suffix(j)) ==> q2.satisfied_by(ex.suffix(j)));
            }
            assert(q1.satisfied_by(ex.suffix(i)) ==> q2.satisfied_by(ex.suffix(i)));
            assert(q1.satisfied_by(ex.suffix(i)));
        }
        assert(exists|i: nat| #[trigger] q2.satisfied_by(ex.suffix(i)));
    }
}


}
