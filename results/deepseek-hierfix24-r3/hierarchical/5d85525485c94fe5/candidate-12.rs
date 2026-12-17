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

proof fn godel_subgoal_2<T, A>(
    f: spec_fn(A, T) -> bool,
    g: spec_fn(A) -> TempPred<T>,
    ex: Execution<T>,
)
requires
    forall |a: A| #[trigger] g(a).satisfied_by(ex) <==> f(a, ex.head()),
ensures
    lift_state(|t: T| exists |a: A| #[trigger] f(a, t)).satisfied_by(ex)
        <==> tla_exists(g).satisfied_by(ex),
{
    assert forall |a: A| #[trigger] f(a, ex.head()) implies g(a).satisfied_by(ex) by {
        assert(g(a).satisfied_by(ex) <==> f(a, ex.head()));
    };
    assert forall |a: A| #[trigger] g(a).satisfied_by(ex) implies f(a, ex.head()) by {
        assert(g(a).satisfied_by(ex) <==> f(a, ex.head()));
    };
    assert((exists |a: A| #[trigger] f(a, ex.head()))
        <==> (exists |a: A| #[trigger] g(a).satisfied_by(ex)));
    assert(lift_state(|t: T| exists |a: A| #[trigger] f(a, t)).satisfied_by(ex)
        <==> (exists |a: A| #[trigger] f(a, ex.head())));
    assert(tla_exists(g).satisfied_by(ex)
        <==> (exists |a: A| #[trigger] g(a).satisfied_by(ex)));
}

proof fn lemma_tla_exists_lift_at<T, A>(
    f: spec_fn(A, T) -> bool,
    g: spec_fn(A) -> TempPred<T>,
    ex: Execution<T>,
)
requires
    forall |a: A| #[trigger] g(a).satisfied_by(ex) <==> f(a, ex.head()),
ensures
    lift_state(|t: T| exists |a: A| #[trigger] f(a, t)).satisfied_by(ex)
        <==> tla_exists(g).satisfied_by(ex),
{
    godel_subgoal_2(f, g, ex);
}

proof fn tla_exists_equality<T, A>(f: spec_fn(A, T) -> bool)
    ensures lift_state(|t| exists |a| #[trigger] f(a, t)) == tla_exists(|a| lift_state(|t| f(a, t))),
{
    let g: spec_fn(A) -> TempPred<T> = |a: A| lift_state(|t: T| f(a, t));

    assert forall |ex: Execution<T>|
        lift_state(|t: T| exists |a: A| #[trigger] f(a, t)).satisfied_by(ex)
            implies tla_exists(g).satisfied_by(ex)
    by {
        assert forall |a: A| #[trigger] g(a).satisfied_by(ex) <==> f(a, ex.head()) by {
            assert(g(a).satisfied_by(ex) <==> f(a, ex.head()));
        };
        lemma_tla_exists_lift_at(f, g, ex);
    };

    assert forall |ex: Execution<T>|
        tla_exists(g).satisfied_by(ex)
            implies lift_state(|t: T| exists |a: A| #[trigger] f(a, t)).satisfied_by(ex)
    by {
        assert forall |a: A| #[trigger] g(a).satisfied_by(ex) <==> f(a, ex.head()) by {
            assert(g(a).satisfied_by(ex) <==> f(a, ex.head()));
        };
        lemma_tla_exists_lift_at(f, g, ex);
    };

    assert(lift_state(|t: T| exists |a: A| #[trigger] f(a, t)).entails(tla_exists(g)));
    assert(tla_exists(g).entails(lift_state(|t: T| exists |a: A| #[trigger] f(a, t))));

    temp_pred_equality(
        lift_state(|t: T| exists |a: A| #[trigger] f(a, t)),
        tla_exists(g),
    );

    assert(tla_exists(g) == tla_exists(|a: A| lift_state(|t: T| f(a, t))));
}


}
