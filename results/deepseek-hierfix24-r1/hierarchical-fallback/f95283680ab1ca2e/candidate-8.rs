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

    pub open spec fn and(self, other: Self) -> Self {
        TempPred::new(|ex: Execution<T>| self.satisfied_by(ex) && other.satisfied_by(ex))
    }

    pub open spec fn or(self, other: Self) -> Self {
        TempPred::new(|ex: Execution<T>| self.satisfied_by(ex) || other.satisfied_by(ex))
    }

    pub open spec fn implies(self, other: Self) -> Self {
        TempPred::new(|ex: Execution<T>| self.satisfied_by(ex) ==> other.satisfied_by(ex))
    }

}


pub open spec fn always<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| forall |i: nat| #[trigger] temp_pred.satisfied_by(ex.suffix(i)))
}

pub open spec fn eventually<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| exists |i: nat| #[trigger] temp_pred.satisfied_by(ex.suffix(i)))
}

pub open spec fn later<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| temp_pred.satisfied_by(ex.suffix(1)))
}

pub open spec fn not<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| !temp_pred.satisfied_by(ex))
}


// File: rules.rs
	#[verifier::external_body]
proof fn later_unfold<T>(ex: Execution<T>, p: TempPred<T>)
    requires later(p).satisfied_by(ex),
    ensures p.satisfied_by(ex.suffix(1)),
	{
		unimplemented!()
	}

	#[verifier::external_body]
proof fn always_unfold<T>(ex: Execution<T>, p: TempPred<T>)
    requires always(p).satisfied_by(ex),
    ensures forall |i: nat| p.satisfied_by(#[trigger] ex.suffix(i)),
	{
		unimplemented!()
	}

	#[verifier::external_body]
proof fn not_eventually_unfold<T>(ex: Execution<T>, p: TempPred<T>)
    requires not(eventually(p)).satisfied_by(ex),
    ensures forall |i| !p.satisfied_by(#[trigger] ex.suffix(i))
	{
		unimplemented!()
	}

	#[verifier::external_body]
proof fn implies_apply<T>(ex: Execution<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        p.implies(q).satisfied_by(ex),
        p.satisfied_by(ex),
    ensures q.satisfied_by(ex),
	{
		unimplemented!()
	}

	#[verifier::external_body]
proof fn always_propagate_forwards<T>(ex: Execution<T>, p: TempPred<T>, i: nat)
    requires always(p).satisfied_by(ex),
    ensures always(p).satisfied_by(ex.suffix(i)),
	{
		unimplemented!()
	}

	#[verifier::external_body]
proof fn always_p_or_eventually_q_rec<T>(ex: Execution<T>, next: TempPred<T>, p: TempPred<T>, q: TempPred<T>, i: nat)
    requires
        forall |idx| p.satisfied_by(ex.suffix(idx)) && next.satisfied_by(ex.suffix(idx)) ==> p.satisfied_by(ex.suffix(idx + 1)) || q.satisfied_by(ex.suffix(idx + 1)),
        forall |idx| next.satisfied_by(#[trigger] ex.suffix(idx)),
        forall |idx| !q.satisfied_by(#[trigger] ex.suffix(idx)),
        p.satisfied_by(ex),
    ensures p.satisfied_by(ex.suffix(i)),
	{
		unimplemented!()
	}

	#[verifier::external_body]
pub proof fn execution_equality<T>(ex1: Execution<T>, ex2: Execution<T>)
    requires forall |i: nat| #[trigger] (ex1.nat_to_state)(i) == (ex2.nat_to_state)(i),
    ensures ex1 == ex2,
	{
		unimplemented!()
	}


proof fn godel_subgoal_0<T>(
    ex: Execution<T>,
    next: TempPred<T>,
    p: TempPred<T>,
    q: TempPred<T>,
)
    requires
        always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex),
    ensures
        forall |i: nat| #[trigger] p.satisfied_by(ex.suffix(i))
            && next.satisfied_by(ex.suffix(i))
            ==> p.satisfied_by(ex.suffix(i + 1))
                || q.satisfied_by(ex.suffix(i + 1)),
{
    always_unfold(ex, p.and(next).implies(later(p).or(later(q))));
    assert forall |i: nat| #[trigger] p.satisfied_by(ex.suffix(i))
        && next.satisfied_by(ex.suffix(i))
        implies p.satisfied_by(ex.suffix(i + 1))
            || q.satisfied_by(ex.suffix(i + 1)) by {
        let target = p.and(next).implies(later(p).or(later(q)));
        assert(target.satisfied_by(ex.suffix(i)));
        assert(p.and(next).satisfied_by(ex.suffix(i)));
        implies_apply(ex.suffix(i), p.and(next), later(p).or(later(q)));
        assert(later(p).or(later(q)).satisfied_by(ex.suffix(i)));

        assert forall |j: nat| #[trigger] (((ex.suffix(i)).suffix(1)).nat_to_state)(j)
            == ((ex.suffix(i + 1)).nat_to_state)(j) by {
            assert((j + 1) + i == j + (i + 1));
        };
        execution_equality((ex.suffix(i)).suffix(1), ex.suffix(i + 1));

        if later(p).satisfied_by(ex.suffix(i)) {
            later_unfold(ex.suffix(i), p);
            assert(p.satisfied_by((ex.suffix(i)).suffix(1)));
            assert(p.satisfied_by(ex.suffix(i + 1)));
        } else {
            assert(later(q).satisfied_by(ex.suffix(i)));
            later_unfold(ex.suffix(i), q);
            assert(q.satisfied_by((ex.suffix(i)).suffix(1)));
            assert(q.satisfied_by(ex.suffix(i + 1)));
        }
    }
}

proof fn godel_subgoal_1<T>(
    ex: Execution<T>,
    next: TempPred<T>,
    p: TempPred<T>,
    q: TempPred<T>,
    k: nat,
)
    requires
        forall |i: nat| #[trigger] p.satisfied_by(ex.suffix(i))
            && next.satisfied_by(ex.suffix(i))
            ==> p.satisfied_by(ex.suffix(i + 1))
                || q.satisfied_by(ex.suffix(i + 1)),
        forall |i: nat| next.satisfied_by(#[trigger] ex.suffix(i)),
        forall |j: nat| !q.satisfied_by(#[trigger] ex.suffix(k + j)),
        p.satisfied_by(ex.suffix(k)),
    ensures
        forall |j: nat| p.satisfied_by(#[trigger] ex.suffix(k + j)),
{
    let exk = ex.suffix(k);

    assert forall |idx: nat| #[trigger] p.satisfied_by(exk.suffix(idx))
        && next.satisfied_by(exk.suffix(idx))
        implies p.satisfied_by(exk.suffix(idx + 1))
            || q.satisfied_by(exk.suffix(idx + 1)) by {
        assert forall |m: nat| #[trigger] ((exk.suffix(idx)).nat_to_state)(m)
            == ((ex.suffix(k + idx)).nat_to_state)(m) by {
            assert((m + idx) + k == m + (k + idx));
        };
        execution_equality(exk.suffix(idx), ex.suffix(k + idx));

        assert(p.satisfied_by(ex.suffix(k + idx)));
        assert(next.satisfied_by(ex.suffix(k + idx)));
        assert(p.satisfied_by(ex.suffix(k + idx))
            && next.satisfied_by(ex.suffix(k + idx)));
        assert(p.satisfied_by(ex.suffix(k + idx + 1))
            || q.satisfied_by(ex.suffix(k + idx + 1)));

        assert forall |m: nat| #[trigger] ((exk.suffix(idx + 1)).nat_to_state)(m)
            == ((ex.suffix(k + idx + 1)).nat_to_state)(m) by {
            assert((m + (idx + 1)) + k == m + (k + idx + 1));
        };
        execution_equality(exk.suffix(idx + 1), ex.suffix(k + idx + 1));
        assert(p.satisfied_by(exk.suffix(idx + 1))
            || q.satisfied_by(exk.suffix(idx + 1)));
    };

    assert forall |idx: nat| next.satisfied_by(#[trigger] exk.suffix(idx)) by {
        assert forall |m: nat| #[trigger] ((exk.suffix(idx)).nat_to_state)(m)
            == ((ex.suffix(k + idx)).nat_to_state)(m) by {
            assert((m + idx) + k == m + (k + idx));
        };
        execution_equality(exk.suffix(idx), ex.suffix(k + idx));
        assert(next.satisfied_by(ex.suffix(k + idx)));
    };

    assert forall |idx: nat| !q.satisfied_by(#[trigger] exk.suffix(idx)) by {
        assert forall |m: nat| #[trigger] ((exk.suffix(idx)).nat_to_state)(m)
            == ((ex.suffix(k + idx)).nat_to_state)(m) by {
            assert((m + idx) + k == m + (k + idx));
        };
        execution_equality(exk.suffix(idx), ex.suffix(k + idx));
        assert(!q.satisfied_by(ex.suffix(k + idx)));
    };

    assert(p.satisfied_by(exk));

    assert forall |j: nat| #[trigger] p.satisfied_by(ex.suffix(k + j)) by {
        always_p_or_eventually_q_rec(exk, next, p, q, j);

        assert forall |m: nat| #[trigger] ((exk.suffix(j)).nat_to_state)(m)
            == ((ex.suffix(k + j)).nat_to_state)(m) by {
            assert((m + j) + k == m + (k + j));
        };
        execution_equality(exk.suffix(j), ex.suffix(k + j));
        assert(p.satisfied_by(ex.suffix(k + j)));
    };
}

proof fn godel_subgoal_2<T>(
    ex: Execution<T>,
    next: TempPred<T>,
    p: TempPred<T>,
    q: TempPred<T>,
    k: nat,
)
    requires
        forall |i: nat| #[trigger] p.satisfied_by(ex.suffix(i))
            && next.satisfied_by(ex.suffix(i))
            ==> p.satisfied_by(ex.suffix(i + 1))
                || q.satisfied_by(ex.suffix(i + 1)),
        forall |i: nat| next.satisfied_by(#[trigger] ex.suffix(i)),
        p.satisfied_by(ex.suffix(k)),
    ensures
        always(p).satisfied_by(ex.suffix(k))
            || eventually(q).satisfied_by(ex.suffix(k)),
{
    if exists |j: nat| #[trigger] q.satisfied_by(ex.suffix(k + j)) {
        let j: nat = choose |j: nat| #[trigger] q.satisfied_by(ex.suffix(k + j));

        assert forall |m: nat| #[trigger] (((ex.suffix(k)).suffix(j)).nat_to_state)(m)
            == ((ex.suffix(k + j)).nat_to_state)(m) by {
            assert((m + j) + k == m + (k + j));
        };
        execution_equality((ex.suffix(k)).suffix(j), ex.suffix(k + j));

        assert(q.satisfied_by((ex.suffix(k)).suffix(j)));
        assert(exists |i: nat| #[trigger] q.satisfied_by((ex.suffix(k)).suffix(i)));
        assert(eventually(q).satisfied_by(ex.suffix(k)));
        assert(always(p).satisfied_by(ex.suffix(k))
            || eventually(q).satisfied_by(ex.suffix(k)));
    } else {
        assert forall |j: nat| !q.satisfied_by(#[trigger] ex.suffix(k + j)) by {
            if q.satisfied_by(ex.suffix(k + j)) {
                assert(exists |i: nat| #[trigger] q.satisfied_by(ex.suffix(k + i)));
            }
        };

        godel_subgoal_1(ex, next, p, q, k);

        assert forall |i: nat| p.satisfied_by((ex.suffix(k)).suffix(i)) by {
            assert forall |m: nat| #[trigger] (((ex.suffix(k)).suffix(i)).nat_to_state)(m)
                == ((ex.suffix(k + i)).nat_to_state)(m) by {
                assert((m + i) + k == m + (k + i));
            };
            execution_equality((ex.suffix(k)).suffix(i), ex.suffix(k + i));
            assert(p.satisfied_by(ex.suffix(k + i)));
        };

        assert(always(p).satisfied_by(ex.suffix(k)));
        assert(always(p).satisfied_by(ex.suffix(k))
            || eventually(q).satisfied_by(ex.suffix(k)));
    }
}

proof fn step_from_always_implication<T>(
    ex: Execution<T>,
    next: TempPred<T>,
    p: TempPred<T>,
    q: TempPred<T>,
)
    requires
        always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex),
    ensures
        forall |i: nat| #[trigger] p.satisfied_by(ex.suffix(i))
            && next.satisfied_by(ex.suffix(i))
            ==> p.satisfied_by(ex.suffix(i + 1))
                || q.satisfied_by(ex.suffix(i + 1)),
{
    godel_subgoal_0(ex, next, p, q);
}

proof fn p_implies_always_or_eventually_at<T>(
    ex: Execution<T>,
    next: TempPred<T>,
    p: TempPred<T>,
    q: TempPred<T>,
    k: nat,
)
    requires
        forall |i: nat| #[trigger] p.satisfied_by(ex.suffix(i))
            && next.satisfied_by(ex.suffix(i))
            ==> p.satisfied_by(ex.suffix(i + 1))
                || q.satisfied_by(ex.suffix(i + 1)),
        forall |i: nat| next.satisfied_by(#[trigger] ex.suffix(i)),
        p.satisfied_by(ex.suffix(k)),
    ensures
        always(p).satisfied_by(ex.suffix(k))
            || eventually(q).satisfied_by(ex.suffix(k)),
{
    godel_subgoal_2(ex, next, p, q, k);
}

proof fn always_p_or_eventually_q<T>(ex: Execution<T>, next: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex),
        always(next).satisfied_by(ex),
    ensures always(p.implies(always(p).or(eventually(q)))).satisfied_by(ex),
{
    step_from_always_implication(ex, next, p, q);
    always_unfold(ex, next);

    assert forall |k: nat| #[trigger] (p.implies(always(p).or(eventually(q)))).satisfied_by(ex.suffix(k)) by {
        if p.satisfied_by(ex.suffix(k)) {
            p_implies_always_or_eventually_at(ex, next, p, q, k);
            assert((always(p).or(eventually(q))).satisfied_by(ex.suffix(k)));
        }
        assert((p.implies(always(p).or(eventually(q)))).satisfied_by(ex.suffix(k)));
    };

    assert(always(p.implies(always(p).or(eventually(q)))).satisfied_by(ex));
}

}
