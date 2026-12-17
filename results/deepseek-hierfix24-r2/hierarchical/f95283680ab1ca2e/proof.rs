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


proof fn godel_subgoal_0<T>(ex: Execution<T>, next: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex),
        always(next).satisfied_by(ex),
    ensures
        forall |idx: nat| #[trigger] p.satisfied_by(ex.suffix(idx)) ==> p.satisfied_by(ex.suffix(idx + 1)) || q.satisfied_by(ex.suffix(idx + 1)),
{
    always_unfold(ex, p.and(next).implies(later(p).or(later(q))));
    always_unfold(ex, next);

    assert forall |idx: nat| #[trigger] p.satisfied_by(ex.suffix(idx)) implies
        p.satisfied_by(ex.suffix(idx + 1)) || q.satisfied_by(ex.suffix(idx + 1))
    by {
        assert(next.satisfied_by(ex.suffix(idx)));
        assert((p.and(next)).satisfied_by(ex.suffix(idx)));
        assert((p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex.suffix(idx)));

        implies_apply(
            ex.suffix(idx),
            p.and(next),
            later(p).or(later(q)),
        );

        assert(later(p).satisfied_by(ex.suffix(idx)) || later(q).satisfied_by(ex.suffix(idx)));

        assert forall |i: nat| #[trigger] ((ex.suffix(idx).suffix(1)).nat_to_state)(i)
            == (ex.suffix(idx + 1).nat_to_state)(i)
        by {
        };

        execution_equality(ex.suffix(idx).suffix(1), ex.suffix(idx + 1));
        assert(ex.suffix(idx).suffix(1) == ex.suffix(idx + 1));

        if later(p).satisfied_by(ex.suffix(idx)) {
            assert(p.satisfied_by(ex.suffix(idx).suffix(1)));
            assert(p.satisfied_by(ex.suffix(idx + 1)));
        } else {
            assert(later(q).satisfied_by(ex.suffix(idx)));
            assert(q.satisfied_by(ex.suffix(idx).suffix(1)));
            assert(q.satisfied_by(ex.suffix(idx + 1)));
        }
    };
}

proof fn godel_subgoal_1<T>(
    ex: Execution<T>,
    next: TempPred<T>,
    p: TempPred<T>,
    q: TempPred<T>,
    i: nat,
)
requires
    forall |idx: nat| #[trigger] p.satisfied_by(ex.suffix(idx)) ==> p.satisfied_by(ex.suffix(idx + 1)) || q.satisfied_by(ex.suffix(idx + 1)),
    always(next).satisfied_by(ex),
    forall |k: nat| !q.satisfied_by(#[trigger] ex.suffix(i + k)),
    p.satisfied_by(ex.suffix(i)),
ensures
    always(p).satisfied_by(ex.suffix(i)),
{
    always_propagate_forwards(ex, next, i);
    always_unfold(ex.suffix(i), next);

    assert forall |idx: nat| #[trigger] p.satisfied_by((ex.suffix(i)).suffix(idx))
        && next.satisfied_by((ex.suffix(i)).suffix(idx))
        implies
        p.satisfied_by((ex.suffix(i)).suffix(idx + 1))
        || q.satisfied_by((ex.suffix(i)).suffix(idx + 1))
    by {
        assert forall |j: nat| #[trigger] (((ex.suffix(i)).suffix(idx)).nat_to_state)(j)
            == (ex.suffix(i + idx).nat_to_state)(j)
        by {
        };
        execution_equality((ex.suffix(i)).suffix(idx), ex.suffix(i + idx));

        assert forall |j: nat| #[trigger] (((ex.suffix(i)).suffix(idx + 1)).nat_to_state)(j)
            == (ex.suffix(i + idx + 1).nat_to_state)(j)
        by {
        };
        execution_equality((ex.suffix(i)).suffix(idx + 1), ex.suffix(i + idx + 1));

        assert(p.satisfied_by(ex.suffix(i + idx)));
        assert(p.satisfied_by(ex.suffix(i + idx + 1)) || q.satisfied_by(ex.suffix(i + idx + 1)));
    };

    assert forall |idx: nat| !q.satisfied_by(#[trigger] (ex.suffix(i)).suffix(idx)) by {
        assert forall |j: nat| #[trigger] (((ex.suffix(i)).suffix(idx)).nat_to_state)(j)
            == (ex.suffix(i + idx).nat_to_state)(j)
        by {
        };
        execution_equality((ex.suffix(i)).suffix(idx), ex.suffix(i + idx));
        assert(!q.satisfied_by(ex.suffix(i + idx)));
    };

    assert forall |j: nat| #[trigger] p.satisfied_by((ex.suffix(i)).suffix(j)) by {
        always_p_or_eventually_q_rec(ex.suffix(i), next, p, q, j);
    };

    assert(always(p).satisfied_by(ex.suffix(i)));
}

proof fn godel_subgoal_2<T>(
    ex: Execution<T>,
    next: TempPred<T>,
    p: TempPred<T>,
    q: TempPred<T>,
    i: nat,
)
requires
    forall |idx: nat| #[trigger] p.satisfied_by(ex.suffix(idx)) ==> p.satisfied_by(ex.suffix(idx + 1)) || q.satisfied_by(ex.suffix(idx + 1)),
    always(next).satisfied_by(ex),
    p.satisfied_by(ex.suffix(i)),
ensures
    always(p).satisfied_by(ex.suffix(i)) || eventually(q).satisfied_by(ex.suffix(i)),
{
    if exists |k: nat| #[trigger] q.satisfied_by(ex.suffix(i + k)) {
        let k: nat = choose |k: nat| #[trigger] q.satisfied_by(ex.suffix(i + k));
        assert(q.satisfied_by(ex.suffix(i + k)));

        assert forall |j: nat| #[trigger] (((ex.suffix(i)).suffix(k)).nat_to_state)(j)
            == (ex.suffix(i + k).nat_to_state)(j)
        by {
        };
        execution_equality((ex.suffix(i)).suffix(k), ex.suffix(i + k));
        assert((ex.suffix(i)).suffix(k) == ex.suffix(i + k));

        assert(q.satisfied_by((ex.suffix(i)).suffix(k)));
        assert(eventually(q).satisfied_by(ex.suffix(i)));
        assert(always(p).satisfied_by(ex.suffix(i)) || eventually(q).satisfied_by(ex.suffix(i)));
    } else {
        assert forall |k: nat| !q.satisfied_by(#[trigger] ex.suffix(i + k)) by {
        };

        godel_subgoal_1(ex, next, p, q, i);
        assert(always(p).satisfied_by(ex.suffix(i)));
        assert(always(p).satisfied_by(ex.suffix(i)) || eventually(q).satisfied_by(ex.suffix(i)));
    }
}

proof fn godel_subgoal_3<T>(
    ex: Execution<T>,
    p: TempPred<T>,
    q: TempPred<T>,
)
    requires
        forall |i: nat| #[trigger] p.satisfied_by(ex.suffix(i)) ==>
            always(p).satisfied_by(ex.suffix(i)) || eventually(q).satisfied_by(ex.suffix(i)),
    ensures
        always(p.implies(always(p).or(eventually(q)))).satisfied_by(ex),
{
    assert forall |i: nat|
        #[trigger] (p.implies(always(p).or(eventually(q)))).satisfied_by(ex.suffix(i))
    by {
        if p.satisfied_by(ex.suffix(i)) {
            assert(
                always(p).satisfied_by(ex.suffix(i))
                || eventually(q).satisfied_by(ex.suffix(i))
            );
        }
    };

    assert(always(p.implies(always(p).or(eventually(q)))).satisfied_by(ex));
}

proof fn lemma_extract_step<T>(
    ex: Execution<T>,
    next: TempPred<T>,
    p: TempPred<T>,
    q: TempPred<T>,
)
requires
    always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex),
    always(next).satisfied_by(ex),
ensures
    forall |idx: nat| #[trigger] p.satisfied_by(ex.suffix(idx)) ==>
        p.satisfied_by(ex.suffix(idx + 1)) || q.satisfied_by(ex.suffix(idx + 1)),
{
    godel_subgoal_0(ex, next, p, q);
}

proof fn lemma_p_at_suffix_implies_always_or_eventually<T>(
    ex: Execution<T>,
    next: TempPred<T>,
    p: TempPred<T>,
    q: TempPred<T>,
    i: nat,
)
requires
    forall |idx: nat| #[trigger] p.satisfied_by(ex.suffix(idx)) ==>
        p.satisfied_by(ex.suffix(idx + 1)) || q.satisfied_by(ex.suffix(idx + 1)),
    always(next).satisfied_by(ex),
ensures
    p.satisfied_by(ex.suffix(i)) ==>
        always(p).satisfied_by(ex.suffix(i)) || eventually(q).satisfied_by(ex.suffix(i)),
{
    if p.satisfied_by(ex.suffix(i)) {
        godel_subgoal_2(ex, next, p, q, i);
    }
}

proof fn lemma_pointwise_to_always_implies<T>(
    ex: Execution<T>,
    p: TempPred<T>,
    q: TempPred<T>,
)
requires
    forall |i: nat| #[trigger] p.satisfied_by(ex.suffix(i)) ==>
        always(p).satisfied_by(ex.suffix(i)) || eventually(q).satisfied_by(ex.suffix(i)),
ensures
    always(p.implies(always(p).or(eventually(q)))).satisfied_by(ex),
{
    godel_subgoal_3(ex, p, q);
}

proof fn always_p_or_eventually_q<T>(ex: Execution<T>, next: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex),
        always(next).satisfied_by(ex),
    ensures always(p.implies(always(p).or(eventually(q)))).satisfied_by(ex),
{
    lemma_extract_step(ex, next, p, q);

    assert forall |i: nat| #[trigger] p.satisfied_by(ex.suffix(i)) implies
        always(p).satisfied_by(ex.suffix(i)) || eventually(q).satisfied_by(ex.suffix(i))
    by {
        lemma_p_at_suffix_implies_always_or_eventually(ex, next, p, q, i);
    };

    lemma_pointwise_to_always_implies(ex, p, q);
}

}
