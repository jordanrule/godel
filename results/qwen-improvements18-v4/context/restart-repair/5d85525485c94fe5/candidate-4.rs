use vstd::prelude::*;

fn main() {}

verus!{

pub type StatePred<T> = spec_fn(T) -> bool;

// File: defs.rs
pub struct Execution<T> {
    pub nat_to_state: spec_fn(nat) -> T,
}

impl<T> Execution<T> {

    pub open spec fn head(self) -> T {
        (self.nat_to_state)(0)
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

    pub open spec fn entails(self, other: Self) -> bool {
        valid(self.implies(other))
    }

}


pub open spec fn lift_state<T>(state_pred: StatePred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| state_pred(ex.head()))
}

pub open spec fn tla_exists<T, A>(a_to_temp_pred: spec_fn(A) -> TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| exists |a: A| #[trigger] a_to_temp_pred(a).satisfied_by(ex))
}

pub open spec fn valid<T>(temp_pred: TempPred<T>) -> bool {
    forall |ex: Execution<T>| temp_pred.satisfied_by(ex)
}


// File: rules.rs
	#[verifier::external_body]
pub proof fn temp_pred_equality<T>(p: TempPred<T>, q: TempPred<T>)
    requires
        p.entails(q),
        q.entails(p),
    ensures p == q,
	{
		unimplemented!()
	}

proof fn tla_exists_equality<T, A>(f: spec_fn(A, T) -> bool)
    ensures lift_state(|t| exists |a| #[trigger] f(a, t)) == tla_exists(|a| lift_state(|t| f(a, t))),
{
    let lhs = lift_state(|t| exists |a| #[trigger] f(a, t));
    let rhs = tla_exists(|a| lift_state(|t| f(a, t)));
    assert(lhs == rhs) by {
        reveal(TempPred::new);
        assert forall|ex: Execution<T>| lhs.satisfied_by(ex) <==> rhs.satisfied_by(ex) by {
            reveal(TempPred::satisfied_by);
            reveal(lift_state);
            reveal(tla_exists);
            reveal(TempPred::new);
            assert(lhs.satisfied_by(ex) <==> exists |a| f(a, ex.head())) by {
                reveal(lift_state);
                assert(lhs.satisfied_by(ex) <==> (|t| exists |a| #[trigger] f(a, t))(ex.head())) by {
                    reveal(TempPred::satisfied_by);
                    reveal(lift_state);
                };
                assert((|t| exists |a| #[trigger] f(a, t))(ex.head()) <==> exists |a| f(a, ex.head())) by {
                    reveal(Execution::head);
                };
            };
            assert(rhs.satisfied_by(ex) <==> exists |a| lift_state(|t| f(a, t)).satisfied_by(ex)) by {
                reveal(tla_exists);
            };
            assert forall|a: A| lift_state(|t| f(a, t)).satisfied_by(ex) <==> f(a, ex.head()) by {
                reveal(lift_state);
                reveal(TempPred::satisfied_by);
            };
            assert(exists |a| lift_state(|t| f(a, t)).satisfied_by(ex) <==> exists |a| f(a, ex.head())) by {
                assert forall|a: A| #[trigger] lift_state(|t| f(a, t)).satisfied_by(ex) <==> f(a, ex.head()) by {
                    reveal(lift_state);
                    reveal(TempPred::satisfied_by);
                };
            };
        };
    };
}


}
