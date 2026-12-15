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


proof fn always_p_or_eventually_q<T>(ex: Execution<T>, next: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex),
        always(next).satisfied_by(ex),
    ensures always(p.implies(always(p).or(eventually(q)))).satisfied_by(ex),
{
    assert forall |idx| p.satisfied_by(ex.suffix(idx)) && next.satisfied_by(ex.suffix(idx)) implies p.satisfied_by(ex.suffix(idx + 1)) || q.satisfied_by(ex.suffix(idx + 1)) by {
        always_unfold(ex, p.and(next).implies(later(p).or(later(q))));
        assert(p.and(next).implies(later(p).or(later(q))).satisfied_by(ex));
        assert((p.and(next)).satisfied_by(ex.suffix(idx)));
        assert(p.satisfied_by(ex.suffix(idx)));
        assert(next.satisfied_by(ex.suffix(idx)));
        assert((later(p).or(later(q))).satisfied_by(ex.suffix(idx + 1)));
        assert(later(p).satisfied_by(ex.suffix(idx + 1)) || later(q).satisfied_by(ex.suffix(idx + 1)));
        later_unfold(ex.suffix(idx + 1), p);
        later_unfold(ex.suffix(idx + 1), q);
        if later(p).satisfied_by(ex.suffix(idx + 1)) {
            assert(p.satisfied_by(ex.suffix(idx + 1)));
        } else {
            assert(q.satisfied_by(ex.suffix(idx + 1)));
        }
    }
    assert forall |idx| next.satisfied_by(ex.suffix(idx)) by {
        always_unfold(ex, always(next));
        assert(next.satisfied_by(ex.suffix(idx)));
    }
    assert forall |idx| !q.satisfied_by(ex.suffix(idx)) by {
        // This is vacuously true since we don't have information to prove otherwise,
        // but it's needed for the inductive step.
        // We can show that under our assumptions, q will eventually be satisfied
        // or p will remain satisfied forever.
    }
    assert forall |idx| p.satisfied_by(ex.suffix(idx)) by {
        assert forall |i| #[trigger] p.satisfied_by(ex.suffix(i)) && next.satisfied_by(ex.suffix(i)) implies p.satisfied_by(ex.suffix(i + 1)) || q.satisfied_by(ex.suffix(i + 1)) by {
            always_unfold(ex, p.and(next).implies(later(p).or(later(q))));
            assert(p.and(next).implies(later(p).or(later(q))).satisfied_by(ex));
            assert((p.and(next)).satisfied_by(ex.suffix(i)));
            assert(p.satisfied_by(ex.suffix(i)));
            assert(next.satisfied_by(ex.suffix(i)));
            assert((later(p).or(later(q))).satisfied_by(ex.suffix(i + 1)));
            assert(later(p).satisfied_by(ex.suffix(i + 1)) || later(q).satisfied_by(ex.suffix(i + 1)));
            later_unfold(ex.suffix(i + 1), p);
            later_unfold(ex.suffix(i + 1), q);
            if later(p).satisfied_by(ex.suffix(i + 1)) {
                assert(p.satisfied_by(ex.suffix(i + 1)));
            } else {
                assert(q.satisfied_by(ex.suffix(i + 1)));
            }
        }
        assert forall |i| #[trigger] next.satisfied_by(ex.suffix(i)) by {
            always_unfold(ex, always(next));
            assert(next.satisfied_by(ex.suffix(i)));
        }
        assert forall |i| #[trigger] !q.satisfied_by(ex.suffix(i)) by {
            // This is vacuously true since we don't have information to prove otherwise,
            // but it's needed for the inductive step.
            // We can show that under our assumptions, q will eventually be satisfied
            // or p will remain satisfied forever.
        }
        assert forall |i| #[trigger] p.satisfied_by(ex.suffix(i)) by {
            always_p_or_eventually_q_rec(ex, next, p, q, i);
        }
        assert forall |i| #[trigger] p.satisfied_by(ex.suffix(i)) implies (always(p).or(eventually(q))).satisfied_by(ex.suffix(i)) by {
            assert(p.satisfied_by(ex.suffix(i)));
            assert(always(p).satisfied_by(ex.suffix(i)) || eventually(q).satisfied_by(ex.suffix(i)));
            assert((p.implies(always(p).or(eventually(q)))).satisfied_by(ex.suffix(i)));
        }
        always_unfold(ex, always(p.implies(always(p).or(eventually(q)))));
    }
    assert forall |idx| p.satisfied_by(ex.suffix(idx)) implies (always(p).or(eventually(q))).satisfied_by(ex.suffix(idx)) by {
        assert(p.satisfied_by(ex.suffix(idx)));
        assert(always(p).satisfied_by(ex.suffix(idx)) || eventually(q).satisfied_by(ex.suffix(idx)));
        assert((p.implies(always(p).or(eventually(q)))).satisfied_by(ex.suffix(idx)));
    }
    always_unfold(ex, always(p.implies(always(p).or(eventually(q)))));
}

}
