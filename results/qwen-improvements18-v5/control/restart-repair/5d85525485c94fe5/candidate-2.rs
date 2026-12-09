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
    temp_pred_equality(
        lift_state(|t| exists |a| #[trigger] f(a, t)),
        tla_exists(|a| lift_state(|t| f(a, t))),
    );
}

proof fn tla_exists_equality_helper<T, A>(f: spec_fn(A, T) -> bool)
    ensures
        forall |ex: Execution<T>| 
            (exists |a| #[trigger] f(a, ex.head())) <==> 
            exists |a| #[trigger] lift_state(|t| f(a, t)).satisfied_by(ex),
{
    assert forall |ex: Execution<T>| 
        (exists |a| #[trigger] f(a, ex.head())) <==> 
        exists |a| #[trigger] lift_state(|t| f(a, t)).satisfied_by(ex) by {
        let head = ex.head();
        assert((exists |a| #[trigger] f(a, head)) <==> (exists |a| #[trigger] lift_state(|t| f(a, t)).satisfied_by(ex))) by {
            reveal(lift_state(|t| f(a, t)));
            assert forall |a| #[trigger] f(a, head) implies lift_state(|t| f(a, t)).satisfied_by(ex) by {
                reveal(lift_state(|t| f(a, t)));
                assert(f(a, head) ==> lift_state(|t| f(a, t)).satisfied_by(ex));
            }
            assert forall |a| #[trigger] lift_state(|t| f(a, t)).satisfied_by(ex) implies f(a, head) by {
                reveal(lift_state(|t| f(a, t)));
                assert(lift_state(|t| f(a, t)).satisfied_by(ex) ==> f(a, head));
            }
        }
    }
}

proof fn tla_exists_equality_entails_forward<T, A>(f: spec_fn(A, T) -> bool)
    ensures lift_state(|t| exists |a| #[trigger] f(a, t)).entails(tla_exists(|a| lift_state(|t| f(a, t)))),
{
    assert forall |ex: Execution<T>| 
        lift_state(|t| exists |a| #[trigger] f(a, t)).satisfied_by(ex) implies tla_exists(|a| lift_state(|t| f(a, t))).satisfied_by(ex) by {
        let head = ex.head();
        assert(exists |a| #[trigger] f(a, head)) by {
            reveal(lift_state(|t| exists |a| #[trigger] f(a, t)));
            assert(lift_state(|t| exists |a| #[trigger] f(a, t)).satisfied_by(ex) ==> exists |a| #[trigger] f(a, head));
        }
        assert(exists |a| #[trigger] lift_state(|t| f(a, t)).satisfied_by(ex)) by {
            reveal(lift_state(|t| f(a, t)));
            assert forall |a| #[trigger] f(a, head) implies lift_state(|t| f(a, t)).satisfied_by(ex) by {
                reveal(lift_state(|t| f(a, t)));
                assert(f(a, head) ==> lift_state(|t| f(a, t)).satisfied_by(ex));
            }
        }
    }
}

proof fn tla_exists_equality_entails_backward<T, A>(f: spec_fn(A, T) -> bool)
    ensures tla_exists(|a| lift_state(|t| f(a, t))).entails(lift_state(|t| exists |a| #[trigger] f(a, t))),
{
    assert forall |ex: Execution<T>| 
        tla_exists(|a| lift_state(|t| f(a, t))).satisfied_by(ex) implies lift_state(|t| exists |a| #[trigger] f(a, t)).satisfied_by(ex) by {
        let head = ex.head();
        assert(exists |a| #[trigger] f(a, head)) by {
            reveal(lift_state(|t| f(a, t)));
            assert(exists |a| #[trigger] lift_state(|t| f(a, t)).satisfied_by(ex) ==> exists |a| #[trigger] f(a, head));
        }
    }
}

proof fn tla_exists_equality<T, A>(f: spec_fn(A, T) -> bool)
    ensures lift_state(|t| exists |a| #[trigger] f(a, t)) == tla_exists(|a| lift_state(|t| f(a, t))),
{
    tla_exists_equality_helper(f);
    tla_exists_equality_entails_forward(f);
    tla_exists_equality_entails_backward(f);
    temp_pred_equality(
        lift_state(|t| exists |a| #[trigger] f(a, t)),
        tla_exists(|a| lift_state(|t| f(a, t))),
    );
}


}
