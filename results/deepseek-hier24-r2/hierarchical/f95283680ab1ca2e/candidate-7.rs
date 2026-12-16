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


proof fn godel_subgoal_0<T>(ex: Execution<T>, next: TempPred<T>, p: TempPred<T>, q: TempPred<T>, i: nat)
    requires
        always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex),
    ensures
        p.satisfied_by(ex.suffix(i)) && next.satisfied_by(ex.suffix(i))
            ==> p.satisfied_by(ex.suffix(i + 1)) || q.satisfied_by(ex.suffix(i + 1)),
{
    always_unfold(ex, p.and(next).implies(later(p).or(later(q))));
    assert((p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex.suffix(i)));

    assert forall |j: nat|
        #[trigger] ((ex.suffix(i).suffix(1)).nat_to_state)(j)
            == ((ex.suffix(i + 1)).nat_to_state)(j)
    by {
        assert(((ex.suffix(i).suffix(1)).nat_to_state)(j) == (ex.nat_to_state)(j + 1 + i));
        assert(((ex.suffix(i + 1)).nat_to_state)(j) == (ex.nat_to_state)(j + (i + 1)));
    };
    execution_equality(ex.suffix(i).suffix(1), ex.suffix(i + 1));
    assert(ex.suffix(i).suffix(1) == ex.suffix(i + 1));

    if p.satisfied_by(ex.suffix(i)) && next.satisfied_by(ex.suffix(i)) {
        assert(p.and(next).satisfied_by(ex.suffix(i)));
        implies_apply(ex.suffix(i), p.and(next), later(p).or(later(q)));
        assert((later(p).or(later(q))).satisfied_by(ex.suffix(i)));
        assert(later(p).satisfied_by(ex.suffix(i)) || later(q).satisfied_by(ex.suffix(i)));

        if later(p).satisfied_by(ex.suffix(i)) {
            later_unfold(ex.suffix(i), p);
            assert(p.satisfied_by(ex.suffix(i).suffix(1)));
            assert(p.satisfied_by(ex.suffix(i + 1)));
        } else {
            assert(later(q).satisfied_by(ex.suffix(i)));
            later_unfold(ex.suffix(i), q);
            assert(q.satisfied_by(ex.suffix(i).suffix(1)));
            assert(q.satisfied_by(ex.suffix(i + 1)));
        }

        assert(p.satisfied_by(ex.suffix(i + 1)) || q.satisfied_by(ex.suffix(i + 1)));
    }

    assert(p.satisfied_by(ex.suffix(i)) && next.satisfied_by(ex.suffix(i))
        ==> p.satisfied_by(ex.suffix(i + 1)) || q.satisfied_by(ex.suffix(i + 1)));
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
        forall |k: nat| !q.satisfied_by(#[trigger] ex.suffix(i + k)),
    ensures
        always(p).satisfied_by(ex.suffix(i)),
{
    let ex_i = ex.suffix(i);

    always_propagate_forwards(
        ex,
        p.and(next).implies(later(p).or(later(q))),
        i,
    );
    always_propagate_forwards(ex, next, i);

    assert(always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex_i));
    assert(always(next).satisfied_by(ex_i));

    always_unfold(ex_i, next);

    assert forall |idx: nat|
        (p.satisfied_by(ex_i.suffix(idx)) && next.satisfied_by(ex_i.suffix(idx)))
            implies p.satisfied_by(ex_i.suffix(idx + 1))
                || q.satisfied_by(ex_i.suffix(idx + 1))
    by {
        godel_subgoal_0(ex_i, next, p, q, idx);
    };

    assert forall |idx: nat| next.satisfied_by(#[trigger] ex_i.suffix(idx)) by {
        assert(next.satisfied_by(ex_i.suffix(idx)));
    };

    assert forall |idx: nat| !q.satisfied_by(#[trigger] ex_i.suffix(idx)) by {
        assert(!q.satisfied_by(ex.suffix(i + idx)));

        assert forall |j: nat|
            #[trigger] ((ex_i.suffix(idx)).nat_to_state)(j)
                == ((ex.suffix(i + idx)).nat_to_state)(j)
        by {
            assert(((ex_i.suffix(idx)).nat_to_state)(j)
                == (ex.nat_to_state)(j + idx + i));
            assert(((ex.suffix(i + idx)).nat_to_state)(j)
                == (ex.nat_to_state)(j + (i + idx)));
            assert(j + idx + i == j + (i + idx));
        };

        execution_equality(ex_i.suffix(idx), ex.suffix(i + idx));
        assert(ex_i.suffix(idx) == ex.suffix(i + idx));
        assert(!q.satisfied_by(ex_i.suffix(idx)));
    };

    assert forall |j: nat| p.satisfied_by(#[trigger] ex_i.suffix(j)) by {
        always_p_or_eventually_q_rec(ex_i, next, p, q, j);
    };

    assert(always(p).satisfied_by(ex_i));
}

proof fn godel_subgoal_2<T>(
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
        (always(p).or(eventually(q))).satisfied_by(ex.suffix(i)),
{
    let ex_i = ex.suffix(i);

    if exists |k: nat| #[trigger] q.satisfied_by(ex.suffix(i + k)) {
        let k: nat = choose |k: nat| #[trigger] q.satisfied_by(ex.suffix(i + k));
        assert(q.satisfied_by(ex.suffix(i + k)));

        assert forall |j: nat|
            #[trigger] ((ex_i.suffix(k)).nat_to_state)(j)
                == ((ex.suffix(i + k)).nat_to_state)(j)
        by {
            assert(((ex_i.suffix(k)).nat_to_state)(j)
                == (ex.nat_to_state)(j + k + i));
            assert(((ex.suffix(i + k)).nat_to_state)(j)
                == (ex.nat_to_state)(j + (i + k)));
            assert(j + k + i == j + (i + k));
        };

        execution_equality(ex_i.suffix(k), ex.suffix(i + k));
        assert(ex_i.suffix(k) == ex.suffix(i + k));
        assert(q.satisfied_by(ex_i.suffix(k)));
        assert(eventually(q).satisfied_by(ex_i));
        assert(always(p).satisfied_by(ex_i) || eventually(q).satisfied_by(ex_i));
        assert((always(p).or(eventually(q))).satisfied_by(ex_i));
    } else {
        assert forall |k: nat| !q.satisfied_by(#[trigger] ex.suffix(i + k)) by {
            if q.satisfied_by(ex.suffix(i + k)) {
                assert(exists |j: nat| #[trigger] q.satisfied_by(ex.suffix(i + j)));
            }
        };

        godel_subgoal_1(ex, next, p, q, i);
        assert(always(p).satisfied_by(ex_i));
        assert(always(p).satisfied_by(ex_i) || eventually(q).satisfied_by(ex_i));
        assert((always(p).or(eventually(q))).satisfied_by(ex_i));
    }
}

proof fn pointwise_p_implies_always_p_or_eventually_q<T>(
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
        (always(p).or(eventually(q))).satisfied_by(ex.suffix(i)),
{
    godel_subgoal_2(ex, next, p, q, i);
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
            pointwise_p_implies_always_p_or_eventually_q(ex, next, p, q, i);
            assert((always(p).or(eventually(q))).satisfied_by(ex.suffix(i)));
        }
        assert(p.satisfied_by(ex.suffix(i))
            ==> (always(p).or(eventually(q))).satisfied_by(ex.suffix(i)));
    };

    assert(always(p.implies(always(p).or(eventually(q)))).satisfied_by(ex));
}

}
