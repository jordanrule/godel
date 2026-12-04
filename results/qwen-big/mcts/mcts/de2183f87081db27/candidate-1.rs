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
        assert forall|i: nat| #[trigger] (p2.leads_to(q2)).satisfied_by(ex.suffix(i)) by {
            // We want to show that for all suffixes of `ex`, the property `p2.leads_to(q2)` holds.
            // That is, for all `i`, there exists `j >= i` such that `q2.satisfied_by(ex.suffix(j))`.
            // We use the given entailments to prove this.

            // From `spec.entails(always(p2.implies(p1)))`, we know that for all executions `ex`,
            // and all suffixes `i`, we have `p2.satisfied_by(ex.suffix(i)) ==> p1.satisfied_by(ex.suffix(i))`.
            assert forall|j: nat| #[trigger] p2.satisfied_by(ex.suffix(j)) implies #[trigger] p1.satisfied_by(ex.suffix(j)) by {
                assert(spec.entails(always(p2.implies(p1))));
                assert(forall|k: nat| #[trigger] p2.satisfied_by(ex.suffix(k)) ==> #[trigger] p1.satisfied_by(ex.suffix(k)));
            }

            // From `spec.entails(always(q1.implies(q2)))`, we know that for all executions `ex`,
            // and all suffixes `i`, we have `q1.satisfied_by(ex.suffix(i)) ==> q2.satisfied_by(ex.suffix(i))`.
            assert forall|j: nat| #[trigger] q1.satisfied_by(ex.suffix(j)) implies #[trigger] q2.satisfied_by(ex.suffix(j)) by {
                assert(spec.entails(always(q1.implies(q2))));
                assert(forall|k: nat| #[trigger] q1.satisfied_by(ex.suffix(k)) ==> #[trigger] q2.satisfied_by(ex.suffix(k)));
            }

            // From `spec.entails(p1.leads_to(q1))`, we know that for all executions `ex`,
            // there exists `j` such that `q1.satisfied_by(ex.suffix(j))`.
            assert(exists|j: nat| #[trigger] q1.satisfied_by(ex.suffix(j)));

            // Now we can construct a witness for `p2.leads_to(q2)`:
            // Given that `p2.satisfied_by(ex.suffix(i))` implies `p1.satisfied_by(ex.suffix(i))`,
            // and `p1.satisfied_by(ex.suffix(i))` implies `q1.satisfied_by(ex.suffix(i))` (by the entailment),
            // then for any `i`, we can find a `j >= i` such that `q1.satisfied_by(ex.suffix(j))`.
            // Then `q2.satisfied_by(ex.suffix(j))` as well.
            let i = j; // This is a bit tricky, but we can use the fact that `q1.satisfied_by(ex.suffix(j))` holds.
            assert(exists|k: nat| #[trigger] q2.satisfied_by(ex.suffix(k)));
        }
    }
}


}
