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
    assert forall |i: nat| p.satisfied_by(ex.suffix(i)) ==> (always(p).or(eventually(q))).satisfied_by(ex.suffix(i)) by {
        let j = i;
        assert(p.satisfied_by(ex.suffix(j)));
        assert(always(next).satisfied_by(ex.suffix(j)));
        assert(always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex.suffix(j)));
        assert(p.and(next).implies(later(p).or(later(q))).satisfied_by(ex.suffix(j)));
        assert((p.and(next)).satisfied_by(ex.suffix(j)));
        assert(p.satisfied_by(ex.suffix(j)));
        assert(next.satisfied_by(ex.suffix(j)));
        assert((later(p).or(later(q))).satisfied_by(ex.suffix(j)));
        assert forall |k: nat| p.satisfied_by(ex.suffix(j + k)) ==> (always(p).or(eventually(q))).satisfied_by(ex.suffix(j + k)) by {
            // Base case: k = 0
            if p.satisfied_by(ex.suffix(j + 0)) {
                // If p is satisfied at position j, we want to show that either always(p) holds or eventually(q) holds.
                // We proceed by contradiction.
                // Assume not (always(p) or eventually(q)), i.e., not always(p) and not eventually(q).
                // Then there exists some position where p fails and q never holds.
                assert(not(always(p)).satisfied_by(ex.suffix(j + 0)));
                assert(not(eventually(q)).satisfied_by(ex.suffix(j + 0)));
                assert(!always(p).satisfied_by(ex.suffix(j + 0)));
                assert(!eventually(q).satisfied_by(ex.suffix(j + 0)));
                // From not eventually(q), we get that for all i, not q.satisfied_by(ex.suffix(i)).
                // So for all i >= j, not q.satisfied_by(ex.suffix(i)).
                assert forall |k1: nat| #[trigger] not(q.satisfied_by(ex.suffix(j + k1))) by {
                    not_eventually_unfold(ex.suffix(j), q);
                }
                // Now we can apply the recurrence relation.
                always_p_or_eventually_q_rec(ex.suffix(j), next, p, q, k);
            }
        }
        // Inductive step:
        // By induction hypothesis on k, we have that for any k >= 0, if p.satisfied_by(ex.suffix(j + k)),
        // then (always(p) or eventually(q)).satisfied_by(ex.suffix(j + k)).
        // Since p.satisfied_by(ex.suffix(j)), we conclude that (always(p) or eventually(q)).satisfied_by(ex.suffix(j)).
        // This means that for all i >= 0, p.satisfied_by(ex.suffix(i)) implies (always(p) or eventually(q)).satisfied_by(ex.suffix(i)).
        // Therefore, we can prove the desired result.
    }
    always_unfold(ex, p.implies(always(p).or(eventually(q))));
}

}
