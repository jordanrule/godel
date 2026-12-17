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


proof fn godel_subgoal_0<T>(ex: Execution<T>, i: nat, j: nat)
    ensures
        ex.suffix(i).suffix(j) == ex.suffix(i + j),
{
    assert forall |k: nat| #[trigger] (ex.suffix(i).suffix(j).nat_to_state)(k)
        == (ex.suffix(i + j).nat_to_state)(k)
    by {
        assert((ex.suffix(i).suffix(j).nat_to_state)(k)
            == (ex.nat_to_state)((k + j) + i));
        assert((ex.suffix(i + j).nat_to_state)(k)
            == (ex.nat_to_state)(k + (i + j)));
        assert((k + j) + i == k + (i + j));
    };
    execution_equality(ex.suffix(i).suffix(j), ex.suffix(i + j));
}

proof fn godel_subgoal_1<T>(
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
        p.satisfied_by(ex.suffix(i + 1)) || q.satisfied_by(ex.suffix(i + 1)),
{
    always_unfold(ex, p.and(next).implies(later(p).or(later(q))));
    assert((p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex.suffix(i)));

    always_unfold(ex, next);
    assert(next.satisfied_by(ex.suffix(i)));

    assert((p.and(next)).satisfied_by(ex.suffix(i)));

    implies_apply(
        ex.suffix(i),
        p.and(next),
        later(p).or(later(q)),
    );
    assert((later(p).or(later(q))).satisfied_by(ex.suffix(i)));

    if later(p).satisfied_by(ex.suffix(i)) {
        later_unfold(ex.suffix(i), p);
        godel_subgoal_0(ex, i, 1);
        assert(p.satisfied_by(ex.suffix(i + 1)));
    } else {
        assert(later(q).satisfied_by(ex.suffix(i)));
        later_unfold(ex.suffix(i), q);
        godel_subgoal_0(ex, i, 1);
        assert(q.satisfied_by(ex.suffix(i + 1)));
    }
}

proof fn godel_subgoal_2<T>(
    ex: Execution<T>,
    next: TempPred<T>,
    p: TempPred<T>,
    q: TempPred<T>,
    start: nat,
    k: nat,
)
    requires
        always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex),
        always(next).satisfied_by(ex),
        p.satisfied_by(ex.suffix(start)),
        forall |j: nat| !q.satisfied_by(#[trigger] ex.suffix(start + j)),
    ensures
        p.satisfied_by(ex.suffix(start + k)),
    decreases k,
{
    if k == 0 {
        assert(start + 0 == start);
    } else {
        assert(k >= 1);
        let km1: nat = (k - 1) as nat;
        assert(km1 == k - 1);
        assert(km1 < k);
        godel_subgoal_2(ex, next, p, q, start, km1);
        assert(p.satisfied_by(ex.suffix(start + km1)));
        godel_subgoal_1(ex, next, p, q, start + km1);
        assert(
            p.satisfied_by(ex.suffix(start + km1 + 1))
            || q.satisfied_by(ex.suffix(start + km1 + 1))
        );
        assert(start + km1 + 1 == start + k);
        assert(!q.satisfied_by(ex.suffix(start + k)));
        assert(
            p.satisfied_by(ex.suffix(start + k))
            || q.satisfied_by(ex.suffix(start + k))
        );
        assert(p.satisfied_by(ex.suffix(start + k)));
    }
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
    if eventually(q).satisfied_by(ex.suffix(start)) {
        assert(eventually(q).satisfied_by(ex.suffix(start)));
    } else {
        assert(!eventually(q).satisfied_by(ex.suffix(start)));
        assert(not(eventually(q)).satisfied_by(ex.suffix(start)));

        not_eventually_unfold(ex.suffix(start), q);

        assert forall |j: nat| !q.satisfied_by(#[trigger] ex.suffix(start + j)) by {
            assert(!q.satisfied_by((ex.suffix(start)).suffix(j)));
            godel_subgoal_0(ex, start, j);
            assert((ex.suffix(start)).suffix(j) == ex.suffix(start + j));
        };

        assert forall |i: nat|
            p.satisfied_by(#[trigger] (ex.suffix(start)).suffix(i))
        by {
            godel_subgoal_2(ex, next, p, q, start, i);
            assert(p.satisfied_by(ex.suffix(start + i)));
            godel_subgoal_0(ex, start, i);
            assert((ex.suffix(start)).suffix(i) == ex.suffix(start + i));
            assert(p.satisfied_by((ex.suffix(start)).suffix(i)));
        };

        assert(always(p).satisfied_by(ex.suffix(start)));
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
        always(p).satisfied_by(ex.suffix(i)) || eventually(q).satisfied_by(ex.suffix(i)),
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
            assert(always(p).satisfied_by(ex.suffix(i)) || eventually(q).satisfied_by(ex.suffix(i)));
            assert((always(p).or(eventually(q))).satisfied_by(ex.suffix(i)));
        }
        assert((p.implies(always(p).or(eventually(q)))).satisfied_by(ex.suffix(i)));
    };
    assert(always(p.implies(always(p).or(eventually(q)))).satisfied_by(ex));
}

}
