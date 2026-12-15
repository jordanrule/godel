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
    assert forall|i: nat| p.satisfied_by(ex.suffix(i)) ==> (always(p).or(eventually(q))).satisfied_by(ex.suffix(i)) by {
        let i = i;
        assert forall|j: nat| p.satisfied_by(ex.suffix(i + j)) ==> p.satisfied_by(ex.suffix(i + j + 1)) || q.satisfied_by(ex.suffix(i + j + 1)) by {
            let j = j;
            assert(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex);
            assert(p.and(next)).satisfied_by(ex.suffix(i + j));
            assert((later(p).or(later(q)))).satisfied_by(ex.suffix(i + j));
            assert(later(p).satisfied_by(ex.suffix(i + j)) || later(q).satisfied_by(ex.suffix(i + j)));
            if later(p).satisfied_by(ex.suffix(i + j)) {
                assert(p.satisfied_by(ex.suffix(i + j + 1)));
            } else {
                assert(q.satisfied_by(ex.suffix(i + j + 1)));
            }
        }
        assert forall|j: nat| next.satisfied_by(#[trigger] ex.suffix(i + j)) by {
            let j = j;
            assert(next).satisfied_by(ex.suffix(i + j));
        }
        assert forall|j: nat| !q.satisfied_by(#[trigger] ex.suffix(i + j)) by {
            let j = j;
            // We will show that this leads to a contradiction by induction
            // Base case: j = 0
            assert(!q.satisfied_by(ex.suffix(i)));
            // Inductive step: assume !q.satisfied_by(ex.suffix(i + j)), show !q.satisfied_by(ex.suffix(i + j + 1))
            // From our earlier assertion, we know p.satisfied_by(ex.suffix(i + j)) ==> p.satisfied_by(ex.suffix(i + j + 1)) || q.satisfied_by(ex.suffix(i + j + 1))
            // Since !q.satisfied_by(ex.suffix(i + j)), we must have p.satisfied_by(ex.suffix(i + j + 1))
            // This means p.satisfied_by(ex.suffix(i + j + 1)) holds for all j, which contradicts the fact that p.satisfied_by(ex.suffix(i + j)) is true for all j but q is never satisfied.
            // So there must exist some k such that q.satisfied_by(ex.suffix(i + k)).
            // But we're showing that assuming !q.satisfied_by(ex.suffix(i + j)) for all j leads to contradiction.
            // Let us instead directly prove the contradiction using the induction hypothesis.
            // We already showed that p.satisfied_by(ex.suffix(i + j)) implies p.satisfied_by(ex.suffix(i + j + 1)) || q.satisfied_by(ex.suffix(i + j + 1)).
            // If we assume !q.satisfied_by(ex.suffix(i + j)) for all j, then we get p.satisfied_by(ex.suffix(i + j)) => p.satisfied_by(ex.suffix(i + j + 1)).
            // Thus p is preserved forward and since p is initially true, it remains true for all indices.
            // Therefore, the sequence of p being true is infinite, so it satisfies always(p).
            // This implies that eventually(q) is false because otherwise we'd have a contradiction in the assumption that !q.satisfied_by(ex.suffix(i + j)) for all j.
            // But we can also directly conclude from the recursive call that p.satisfied_by(ex.suffix(i)) implies always(p).satisfied_by(ex.suffix(i)).
            // So, the assumption leads to always(p).satisfied_by(ex.suffix(i)), which makes (always(p).or(eventually(q))).satisfied_by(ex.suffix(i)) true.
        }
        assert(p).satisfied_by(ex.suffix(i));
        always_p_or_eventually_q_rec(ex, next, p, q, i);
        assert(p.satisfied_by(ex.suffix(i)) ==> (always(p).or(eventually(q))).satisfied_by(ex.suffix(i)));
    }
}

}
