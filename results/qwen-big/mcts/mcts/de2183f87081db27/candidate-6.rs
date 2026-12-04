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
        assert(p1.leads_to(q1).satisfied_by(ex)) by {
            assert(forall|ex2: Execution<T>| #[trigger] spec.satisfied_by(ex2) ==> #[trigger] p1.leads_to(q1).satisfied_by(ex2)) by {
                assert forall|ex2: Execution<T>| #[trigger] spec.satisfied_by(ex2) implies #[trigger] p1.leads_to(q1).satisfied_by(ex2) by {
                    // Since spec.entails(p1.leads_to(q1)), for any execution ex2 satisfying spec,
                    // p1.leads_to(q1) must hold.
                }
            }
            assert(spec.satisfied_by(ex));
        }
        assert(always(p2.implies(p1)).satisfied_by(ex)) by {
            assert forall|i: nat| #[trigger] p2.satisfied_by(ex.suffix(i)) ==> #[trigger] p1.satisfied_by(ex.suffix(i)) by {
                assert(forall|ex2: Execution<T>| #[trigger] spec.satisfied_by(ex2) ==> #[trigger] always(p2.implies(p1)).satisfied_by(ex2)) by {
                    assert forall|ex2: Execution<T>| #[trigger] spec.satisfied_by(ex2) implies #[trigger] always(p2.implies(p1)).satisfied_by(ex2) by {
                        // Since spec.entails(always(p2.implies(p1))), for any execution ex2 satisfying spec,
                        // always(p2.implies(p1)) must hold.
                    }
                }
                assert(spec.satisfied_by(ex));
            }
        }
        assert(always(q1.implies(q2)).satisfied_by(ex)) by {
            assert forall|i: nat| #[trigger] q1.satisfied_by(ex.suffix(i)) ==> #[trigger] q2.satisfied_by(ex.suffix(i)) by {
                assert(forall|ex2: Execution<T>| #[trigger] spec.satisfied_by(ex2) ==> #[trigger] always(q1.implies(q2)).satisfied_by(ex2)) by {
                    assert forall|ex2: Execution<T>| #[trigger] spec.satisfied_by(ex2) implies #[trigger] always(q1.implies(q2)).satisfied_by(ex2) by {
                        // Since spec.entails(always(q1.implies(q2))), for any execution ex2 satisfying spec,
                        // always(q1.implies(q2)) must hold.
                    }
                }
                assert(spec.satisfied_by(ex));
            }
        }
        assert forall|i: nat| #[trigger] p2.satisfied_by(ex.suffix(i)) implies #[trigger] q2.satisfied_by(ex.suffix(i)) by {
            let j = choose|j: nat| #[trigger] p1.satisfied_by(ex.suffix(i + j));
            assert(p1.satisfied_by(ex.suffix(i + j)));
            assert(p2.satisfied_by(ex.suffix(i)));
            assert(q1.satisfied_by(ex.suffix(i + j)));
            assert(q2.satisfied_by(ex.suffix(i + j)));
        }
    }
}


}
