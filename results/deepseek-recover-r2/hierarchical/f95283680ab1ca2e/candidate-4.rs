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
    assert forall |k: nat|
        #[trigger] ((ex.suffix(i).suffix(j)).nat_to_state)(k)
            == ((ex.suffix(i + j)).nat_to_state)(k)
    by {
        assert(((ex.suffix(i).suffix(j)).nat_to_state)(k)
            == (ex.nat_to_state)(k + j + i));
        assert(((ex.suffix(i + j)).nat_to_state)(k)
            == (ex.nat_to_state)(k + (i + j)));
        assert(k + j + i == k + (i + j));
    };
    execution_equality(ex.suffix(i).suffix(j), ex.suffix(i + j));
}

proof fn godel_subgoal_1<T>(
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
        forall |k: nat| !q.satisfied_by(#[trigger] ex.suffix(start + k)),
    ensures
        always(p).satisfied_by(ex.suffix(start)),
{
    always_unfold(ex, p.and(next).implies(later(p).or(later(q))));
    always_unfold(ex, next);

    let ex_start = ex.suffix(start);
    assert(p.satisfied_by(ex_start));

    assert forall |idx: nat|
        p.satisfied_by(#[trigger] ex_start.suffix(idx))
            && next.satisfied_by(ex_start.suffix(idx))
        implies
            p.satisfied_by(ex_start.suffix(idx + 1))
                || q.satisfied_by(ex_start.suffix(idx + 1))
    by {
        if p.satisfied_by(ex_start.suffix(idx))
            && next.satisfied_by(ex_start.suffix(idx))
        {
            godel_subgoal_0(ex, start, idx);
            assert(p.satisfied_by(ex.suffix(start + idx)));
            assert(next.satisfied_by(ex.suffix(start + idx)));
            assert(p.and(next).satisfied_by(ex.suffix(start + idx)));
            assert(
                (p.and(next).implies(later(p).or(later(q))))
                    .satisfied_by(ex.suffix(start + idx))
            );
            implies_apply(
                ex.suffix(start + idx),
                p.and(next),
                later(p).or(later(q)),
            );
            assert(
                (later(p).or(later(q)))
                    .satisfied_by(ex.suffix(start + idx))
            );
            assert(
                later(p).satisfied_by(ex.suffix(start + idx))
                    || later(q).satisfied_by(ex.suffix(start + idx))
            );

            godel_subgoal_0(ex, start + idx, 1);
            godel_subgoal_0(ex, start, idx + 1);
            assert((start + idx) + 1 == start + (idx + 1));
            assert(
                ex.suffix(start + idx).suffix(1)
                    == ex.suffix(start + (idx + 1))
            );
            assert(
                ex.suffix(start + idx).suffix(1)
                    == ex_start.suffix(idx + 1)
            );

            if later(p).satisfied_by(ex.suffix(start + idx)) {
                assert(p.satisfied_by(ex.suffix(start + idx).suffix(1)));
                assert(p.satisfied_by(ex_start.suffix(idx + 1)));
            } else {
                assert(later(q).satisfied_by(ex.suffix(start + idx)));
                assert(q.satisfied_by(ex.suffix(start + idx).suffix(1)));
                assert(q.satisfied_by(ex_start.suffix(idx + 1)));
            }
        }
    };

    assert forall |idx: nat|
        next.satisfied_by(#[trigger] ex_start.suffix(idx))
    by {
        godel_subgoal_0(ex, start, idx);
        assert(next.satisfied_by(ex.suffix(start + idx)));
    };

    assert forall |idx: nat|
        !q.satisfied_by(#[trigger] ex_start.suffix(idx))
    by {
        godel_subgoal_0(ex, start, idx);
        assert(!q.satisfied_by(ex.suffix(start + idx)));
    };

    assert forall |idx: nat|
        p.satisfied_by(#[trigger] ex_start.suffix(idx))
    by {
        always_p_or_eventually_q_rec(ex_start, next, p, q, idx);
    };

    assert forall |i: nat|
        p.satisfied_by(#[trigger] (ex.suffix(start)).suffix(i))
    by {
        assert(p.satisfied_by(ex_start.suffix(i)));
    };

    assert(always(p).satisfied_by(ex.suffix(start)));
}

proof fn godel_subgoal_2<T>(
    ex: Execution<T>,
    next: TempPred<T>,
    p: TempPred<T>,
    q: TempPred<T>,
    start: nat,
)
    requires
        always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex),
        always(next).satisfied_by(ex),
    ensures
        p.implies(always(p).or(eventually(q))).satisfied_by(ex.suffix(start)),
{
    let ex_start = ex.suffix(start);

    if p.satisfied_by(ex_start) {
        if eventually(q).satisfied_by(ex_start) {
            assert((always(p).or(eventually(q))).satisfied_by(ex_start));
        } else {
            assert(not(eventually(q)).satisfied_by(ex_start));
            not_eventually_unfold(ex_start, q);

            assert forall |k: nat|
                !q.satisfied_by(#[trigger] ex.suffix(start + k))
            by {
                godel_subgoal_0(ex, start, k);
                assert(ex_start.suffix(k) == ex.suffix(start + k));
                assert(!q.satisfied_by(ex_start.suffix(k)));
            };

            godel_subgoal_1(ex, next, p, q, start);
            assert(always(p).satisfied_by(ex_start));
            assert((always(p).or(eventually(q))).satisfied_by(ex_start));
        }
    }

    assert(
        p.satisfied_by(ex_start)
            ==> (always(p).or(eventually(q))).satisfied_by(ex_start)
    );
    assert(p.implies(always(p).or(eventually(q))).satisfied_by(ex_start));
}

proof fn always_p_or_eventually_q<T>(ex: Execution<T>, next: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex),
        always(next).satisfied_by(ex),
    ensures always(p.implies(always(p).or(eventually(q)))).satisfied_by(ex),
{
assert forall |i: nat|
    #[trigger] p.implies(always(p).or(eventually(q))).satisfied_by(ex.suffix(i))
by {
    godel_subgoal_2(ex, next, p, q, i);
};
assert(always(p.implies(always(p).or(eventually(q)))).satisfied_by(ex));
}

}
