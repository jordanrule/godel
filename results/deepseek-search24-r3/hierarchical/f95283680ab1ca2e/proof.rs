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
    always(next).satisfied_by(ex),
ensures
    forall |i: nat|
        next.satisfied_by(ex.suffix(i))
        && (p.satisfied_by(ex.suffix(i)) && next.satisfied_by(ex.suffix(i))
            ==> p.satisfied_by(ex.suffix(i + 1)) || q.satisfied_by(ex.suffix(i + 1))),
{
    always_unfold(ex, next);
    always_unfold(ex, p.and(next).implies(later(p).or(later(q))));

    assert forall |i: nat|
        next.satisfied_by(ex.suffix(i))
        && (p.satisfied_by(ex.suffix(i)) && next.satisfied_by(ex.suffix(i))
            ==> p.satisfied_by(ex.suffix(i + 1)) || q.satisfied_by(ex.suffix(i + 1)))
    by {
        assert(next.satisfied_by(ex.suffix(i)));

        if p.satisfied_by(ex.suffix(i)) && next.satisfied_by(ex.suffix(i)) {
            assert(p.and(next).satisfied_by(ex.suffix(i)));
            assert((p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex.suffix(i)));

            implies_apply(
                ex.suffix(i),
                p.and(next),
                later(p).or(later(q)),
            );

            assert(later(p).satisfied_by(ex.suffix(i))
                || later(q).satisfied_by(ex.suffix(i)));

            assert forall |j: nat|
                #[trigger] (((ex.suffix(i)).suffix(1)).nat_to_state)(j)
                    == ((ex.suffix(i + 1)).nat_to_state)(j)
            by {
                assert(
                    (((ex.suffix(i)).suffix(1)).nat_to_state)(j)
                        == (ex.nat_to_state)((j + 1) + i)
                );
                assert(
                    ((ex.suffix(i + 1)).nat_to_state)(j)
                        == (ex.nat_to_state)(j + (i + 1))
                );
                assert((j + 1) + i == j + (i + 1));
            };

            execution_equality((ex.suffix(i)).suffix(1), ex.suffix(i + 1));
            assert((ex.suffix(i)).suffix(1) == ex.suffix(i + 1));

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

            assert(p.satisfied_by(ex.suffix(i + 1))
                || q.satisfied_by(ex.suffix(i + 1)));
        }
    };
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
    forall |j: nat| !q.satisfied_by(#[trigger] ex.suffix(start + j)),
ensures
    forall |j: nat| #[trigger] p.satisfied_by(ex.suffix(start + j)),
{
    let ex_start = ex.suffix(start);
    assert(p.satisfied_by(ex_start));

    assert forall |k: nat| #[trigger] ex_start.suffix(k) == ex.suffix(start + k) by {
        assert forall |j: nat|
            #[trigger] ((ex_start.suffix(k)).nat_to_state)(j)
                == ((ex.suffix(start + k)).nat_to_state)(j)
        by {
            assert(
                ((ex_start.suffix(k)).nat_to_state)(j)
                    == (ex.nat_to_state)((j + k) + start)
            );
            assert(
                ((ex.suffix(start + k)).nat_to_state)(j)
                    == (ex.nat_to_state)(j + (start + k))
            );
            assert((j + k) + start == j + (start + k));
        };
        execution_equality(ex_start.suffix(k), ex.suffix(start + k));
    };

    always_unfold(ex, next);
    godel_subgoal_0(ex, next, p, q);

    assert forall |idx: nat| next.satisfied_by(ex_start.suffix(idx)) by {
        assert(next.satisfied_by(ex.suffix(start + idx)));
        assert(ex_start.suffix(idx) == ex.suffix(start + idx));
    };

    assert forall |idx: nat| !q.satisfied_by(#[trigger] ex_start.suffix(idx)) by {
        assert(!q.satisfied_by(ex.suffix(start + idx)));
        assert(ex_start.suffix(idx) == ex.suffix(start + idx));
    };

    assert forall |idx: nat|
        p.satisfied_by(ex_start.suffix(idx))
        && next.satisfied_by(ex_start.suffix(idx))
        implies
        p.satisfied_by(ex_start.suffix(idx + 1))
            || q.satisfied_by(ex_start.suffix(idx + 1))
    by {
        assert(ex_start.suffix(idx) == ex.suffix(start + idx));
        assert(p.satisfied_by(ex.suffix(start + idx)));
        assert(next.satisfied_by(ex.suffix(start + idx)));

        assert(
            next.satisfied_by(ex.suffix(start + idx))
            && (p.satisfied_by(ex.suffix(start + idx))
                && next.satisfied_by(ex.suffix(start + idx))
                ==> p.satisfied_by(ex.suffix(start + idx + 1))
                    || q.satisfied_by(ex.suffix(start + idx + 1)))
        );

        assert(
            p.satisfied_by(ex.suffix(start + idx + 1))
            || q.satisfied_by(ex.suffix(start + idx + 1))
        );

        assert(ex_start.suffix(idx + 1) == ex.suffix(start + (idx + 1)));
        assert(start + (idx + 1) == start + idx + 1);
        assert(ex_start.suffix(idx + 1) == ex.suffix(start + idx + 1));

        assert(
            p.satisfied_by(ex_start.suffix(idx + 1))
            || q.satisfied_by(ex_start.suffix(idx + 1))
        );
    };

    assert forall |j: nat| #[trigger] p.satisfied_by(ex.suffix(start + j)) by {
        always_p_or_eventually_q_rec(ex_start, next, p, q, j);
        assert(p.satisfied_by(ex_start.suffix(j)));
        assert(ex_start.suffix(j) == ex.suffix(start + j));
    };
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
    p.satisfied_by(ex.suffix(start)),
ensures
    always(p).satisfied_by(ex.suffix(start))
        || eventually(q).satisfied_by(ex.suffix(start)),
{
    if exists |j: nat| #[trigger] q.satisfied_by(ex.suffix(start + j)) {
        let j = choose |j: nat| #[trigger] q.satisfied_by(ex.suffix(start + j));

        assert forall |k: nat|
            #[trigger] (((ex.suffix(start)).suffix(j)).nat_to_state)(k)
                == ((ex.suffix(start + j)).nat_to_state)(k)
        by {
            assert(
                (((ex.suffix(start)).suffix(j)).nat_to_state)(k)
                    == (ex.nat_to_state)((k + j) + start)
            );
            assert(
                ((ex.suffix(start + j)).nat_to_state)(k)
                    == (ex.nat_to_state)(k + (start + j))
            );
            assert((k + j) + start == k + (start + j));
        };

        execution_equality((ex.suffix(start)).suffix(j), ex.suffix(start + j));
        assert((ex.suffix(start)).suffix(j) == ex.suffix(start + j));

        assert(q.satisfied_by((ex.suffix(start)).suffix(j)));
        assert(exists |i: nat|
            #[trigger] q.satisfied_by((ex.suffix(start)).suffix(i))
        );
        assert(eventually(q).satisfied_by(ex.suffix(start)));
    } else {
        assert forall |j: nat| !q.satisfied_by(#[trigger] ex.suffix(start + j)) by {
            if q.satisfied_by(ex.suffix(start + j)) {
                assert(exists |k: nat|
                    #[trigger] q.satisfied_by(ex.suffix(start + k))
                );
            }
        };

        godel_subgoal_1(ex, next, p, q, start);

        assert forall |i: nat| p.satisfied_by((ex.suffix(start)).suffix(i)) by {
            assert(p.satisfied_by(ex.suffix(start + i)));

            assert forall |k: nat|
                #[trigger] (((ex.suffix(start)).suffix(i)).nat_to_state)(k)
                    == ((ex.suffix(start + i)).nat_to_state)(k)
            by {
                assert(
                    (((ex.suffix(start)).suffix(i)).nat_to_state)(k)
                        == (ex.nat_to_state)((k + i) + start)
                );
                assert(
                    ((ex.suffix(start + i)).nat_to_state)(k)
                        == (ex.nat_to_state)(k + (start + i))
                );
                assert((k + i) + start == k + (start + i));
            };

            execution_equality((ex.suffix(start)).suffix(i), ex.suffix(start + i));
            assert((ex.suffix(start)).suffix(i) == ex.suffix(start + i));
            assert(p.satisfied_by((ex.suffix(start)).suffix(i)));
        };

        assert(always(p).satisfied_by(ex.suffix(start)));
    }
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
            godel_subgoal_2(ex, next, p, q, i);
            assert(always(p).satisfied_by(ex.suffix(i))
                || eventually(q).satisfied_by(ex.suffix(i)));
            assert((always(p).or(eventually(q))).satisfied_by(ex.suffix(i)));
        }
    };

    assert(always(p.implies(always(p).or(eventually(q)))).satisfied_by(ex));

}

}
