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


proof fn godel_subgoal_0<T>(ex: Execution<T>, a: nat, b: nat)
    ensures ex.suffix(a).suffix(b) == ex.suffix(a + b),
{
    assert forall |i: nat|
        #[trigger] ((ex.suffix(a).suffix(b)).nat_to_state)(i)
            == ((ex.suffix(a + b)).nat_to_state)(i)
    by {
        assert(((ex.suffix(a).suffix(b)).nat_to_state)(i)
            == (ex.nat_to_state)(i + b + a));
        assert(((ex.suffix(a + b)).nat_to_state)(i)
            == (ex.nat_to_state)(i + (a + b)));
    };
    execution_equality(ex.suffix(a).suffix(b), ex.suffix(a + b));
}

proof fn godel_subgoal_1<T>(ex: Execution<T>, next: TempPred<T>, p: TempPred<T>, q: TempPred<T>, idx: nat)
    requires
        always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex),
    ensures
        p.satisfied_by(ex.suffix(idx)) && next.satisfied_by(ex.suffix(idx))
            ==> p.satisfied_by(ex.suffix(idx + 1)) || q.satisfied_by(ex.suffix(idx + 1)),
{
    if p.satisfied_by(ex.suffix(idx)) && next.satisfied_by(ex.suffix(idx)) {
        assert(p.and(next).satisfied_by(ex.suffix(idx)));
        always_unfold(ex, p.and(next).implies(later(p).or(later(q))));
        assert((p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex.suffix(idx)));
        implies_apply(ex.suffix(idx), p.and(next), later(p).or(later(q)));
        assert(later(p).satisfied_by(ex.suffix(idx)) || later(q).satisfied_by(ex.suffix(idx)));
        godel_subgoal_0(ex, idx, 1);
        if later(p).satisfied_by(ex.suffix(idx)) {
            later_unfold(ex.suffix(idx), p);
            assert(p.satisfied_by(ex.suffix(idx + 1)));
        } else {
            assert(later(q).satisfied_by(ex.suffix(idx)));
            later_unfold(ex.suffix(idx), q);
            assert(q.satisfied_by(ex.suffix(idx + 1)));
        }
    }
}

proof fn godel_subgoal_2<T>(ex: Execution<T>, next: TempPred<T>, p: TempPred<T>, q: TempPred<T>, start: nat)
    requires
        always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex),
        always(next).satisfied_by(ex),
        p.satisfied_by(ex.suffix(start)),
        forall |k: nat| !q.satisfied_by(#[trigger] ex.suffix(start + k)),
    ensures forall |k: nat| p.satisfied_by(#[trigger] ex.suffix(start + k)),
{
    assert forall |idx: nat|
        p.satisfied_by((ex.suffix(start)).suffix(idx))
        && next.satisfied_by((ex.suffix(start)).suffix(idx))
        ==> p.satisfied_by((ex.suffix(start)).suffix(idx + 1))
            || q.satisfied_by((ex.suffix(start)).suffix(idx + 1))
    by {
        if p.satisfied_by((ex.suffix(start)).suffix(idx))
            && next.satisfied_by((ex.suffix(start)).suffix(idx))
        {
            godel_subgoal_0(ex, start, idx);
            assert(p.satisfied_by(ex.suffix(start + idx)));
            assert(next.satisfied_by(ex.suffix(start + idx)));
            godel_subgoal_1(ex, next, p, q, start + idx);
            assert(p.satisfied_by(ex.suffix(start + idx + 1))
                || q.satisfied_by(ex.suffix(start + idx + 1)));
            godel_subgoal_0(ex, start, idx + 1);
            assert(p.satisfied_by((ex.suffix(start)).suffix(idx + 1))
                || q.satisfied_by((ex.suffix(start)).suffix(idx + 1)));
        }
    };

    always_unfold(ex, next);
    assert forall |idx: nat|
        #[trigger] next.satisfied_by((ex.suffix(start)).suffix(idx))
    by {
        assert(next.satisfied_by(ex.suffix(start + idx)));
        godel_subgoal_0(ex, start, idx);
        assert(next.satisfied_by((ex.suffix(start)).suffix(idx)));
    };

    assert forall |idx: nat|
        !q.satisfied_by(#[trigger] (ex.suffix(start)).suffix(idx))
    by {
        assert(!q.satisfied_by(ex.suffix(start + idx)));
        godel_subgoal_0(ex, start, idx);
        assert(!q.satisfied_by((ex.suffix(start)).suffix(idx)));
    };

    assert forall |k: nat| p.satisfied_by(#[trigger] ex.suffix(start + k))
    by {
        always_p_or_eventually_q_rec(ex.suffix(start), next, p, q, k);
        assert(p.satisfied_by((ex.suffix(start)).suffix(k)));
        godel_subgoal_0(ex, start, k);
        assert(p.satisfied_by(ex.suffix(start + k)));
    };
}

proof fn godel_subgoal_3<T>(
    ex: Execution<T>,
    next: TempPred<T>,
    p: TempPred<T>,
    q: TempPred<T>,
    start: nat,
)
    requires
        always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex),
        always(next).satisfied_by(ex),
        p.satisfied_by(ex.suffix(start)),
    ensures
        always(p).satisfied_by(ex.suffix(start))
            || eventually(q).satisfied_by(ex.suffix(start)),
{
    if exists |i: nat| #[trigger] q.satisfied_by(ex.suffix(start + i)) {
        assert(exists |i: nat| q.satisfied_by((ex.suffix(start)).suffix(i))) by {
            let i = choose|i: nat| #[trigger] q.satisfied_by(ex.suffix(start + i));
            godel_subgoal_0(ex, start, i);
            assert(q.satisfied_by((ex.suffix(start)).suffix(i)));
        };
        assert(eventually(q).satisfied_by(ex.suffix(start)));
        assert(always(p).satisfied_by(ex.suffix(start))
            || eventually(q).satisfied_by(ex.suffix(start)));
    } else {
        assert forall |k: nat| !q.satisfied_by(#[trigger] ex.suffix(start + k)) by {
            if q.satisfied_by(ex.suffix(start + k)) {
                assert(exists |i: nat| #[trigger] q.satisfied_by(ex.suffix(start + i)));
            }
        };
        godel_subgoal_2(ex, next, p, q, start);
        assert forall |i: nat|
            p.satisfied_by(#[trigger] (ex.suffix(start)).suffix(i))
        by {
            assert(p.satisfied_by(ex.suffix(start + i)));
            godel_subgoal_0(ex, start, i);
            assert(p.satisfied_by((ex.suffix(start)).suffix(i)));
        };
        assert(always(p).satisfied_by(ex.suffix(start)));
        assert(always(p).satisfied_by(ex.suffix(start))
            || eventually(q).satisfied_by(ex.suffix(start)));
    }
}

proof fn p_implies_always_p_or_eventually_q_at<T>(
    ex: Execution<T>,
    next: TempPred<T>,
    p: TempPred<T>,
    q: TempPred<T>,
    i: nat,
)
    requires
        always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex),
        always(next).satisfied_by(ex),
        p.satisfied_by(ex.suffix(i)),
    ensures
        always(p).satisfied_by(ex.suffix(i))
            || eventually(q).satisfied_by(ex.suffix(i)),
{
    godel_subgoal_3(ex, next, p, q, i);
}

proof fn always_p_or_eventually_q<T>(ex: Execution<T>, next: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex),
        always(next).satisfied_by(ex),
    ensures always(p.implies(always(p).or(eventually(q)))).satisfied_by(ex),
{
    assert forall |i: nat|
        #[trigger] (p.implies(always(p).or(eventually(q)))).satisfied_by(ex.suffix(i))
    by {
        if p.satisfied_by(ex.suffix(i)) {
            p_implies_always_p_or_eventually_q_at(ex, next, p, q, i);
            assert(always(p).satisfied_by(ex.suffix(i))
                || eventually(q).satisfied_by(ex.suffix(i)));
        }
    };
    assert(always(p.implies(always(p).or(eventually(q)))).satisfied_by(ex));
}

}
