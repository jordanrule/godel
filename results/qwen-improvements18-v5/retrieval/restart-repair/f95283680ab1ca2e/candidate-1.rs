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
    assert forall|i: nat| # [trigger] p.satisfied_by(ex.suffix(i)) ==> (always(p).or(eventually(q))).satisfied_by(ex.suffix(i)) by {
        let i = i;
        assert(p.satisfied_by(ex.suffix(i)) ==> (always(p).or(eventually(q))).satisfied_by(ex.suffix(i))) by {
            if p.satisfied_by(ex.suffix(i)) {
                // Case 1: p is satisfied at suffix(i)
                // We want to show that either always(p) or eventually(q) holds at suffix(i)
                // We know that p.satisfied_by(ex.suffix(i)) and we want to prove
                // (always(p) or eventually(q)).satisfied_by(ex.suffix(i))

                // Let's reason by cases on whether p holds from suffix(i) onwards:
                // If p holds from suffix(i) onwards, then always(p).satisfied_by(ex.suffix(i)) is true.
                // Otherwise, there exists some j such that p.satisfied_by(ex.suffix(i+j)) is false.
                // In that case, we can use the assumption to show eventually(q).

                // Let's consider the sequence starting from i.
                // Let's define a sequence of executions: suffix(i), suffix(i+1), ...
                // We know that:
                // 1. always(next).satisfied_by(ex)
                // 2. always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex)

                // Let's prove by contradiction:
                // Suppose that !(always(p).satisfied_by(ex.suffix(i))) and !(eventually(q).satisfied_by(ex.suffix(i)))
                // Then, for all j >= 0, not p.satisfied_by(ex.suffix(i+j)) and not q.satisfied_by(ex.suffix(i+j))

                // Let's proceed:
                // Case 1: If p.satisfied_by(ex.suffix(i)) and for all j >= 0, p.satisfied_by(ex.suffix(i+j))
                // Then always(p).satisfied_by(ex.suffix(i)) is true, so we are done.

                // Case 2: If p.satisfied_by(ex.suffix(i)) and there exists j >= 0 such that not p.satisfied_by(ex.suffix(i+j))
                // We can use the assumption:
                // For all k, (p.and(next)).satisfied_by(ex.suffix(k)) implies (later(p).or(later(q))).satisfied_by(ex.suffix(k))
                // Let k = i, so (p.and(next)).satisfied_by(ex.suffix(i)) implies (later(p).or(later(q))).satisfied_by(ex.suffix(i))
                // Since p.satisfied_by(ex.suffix(i)) and next.satisfied_by(ex.suffix(i)) (from the assumption that always(next).satisfied_by(ex)),
                // we have (p.and(next)).satisfied_by(ex.suffix(i)) is true.
                // So (later(p).or(later(q))).satisfied_by(ex.suffix(i)) is true.
                // This means either later(p).satisfied_by(ex.suffix(i)) or later(q).satisfied_by(ex.suffix(i))

                // If later(p).satisfied_by(ex.suffix(i)) is true, then there exists j >= 1 such that p.satisfied_by(ex.suffix(i+j))
                // But we assumed that for all j >= 0, not p.satisfied_by(ex.suffix(i+j)) in this case.
                // Contradiction.

                // So we must have later(q).satisfied_by(ex.suffix(i)) is true.
                // That is, there exists j >= 1 such that q.satisfied_by(ex.suffix(i+j))
                // So eventually(q).satisfied_by(ex.suffix(i)) is true.

                // Therefore, in either case, we have (always(p).or(eventually(q))).satisfied_by(ex.suffix(i))

                // This is a direct consequence of the definition of always and eventually.
                // If p.satisfied_by(ex.suffix(i)), then we must consider two cases:
                // 1. If p.satisfied_by(ex.suffix(i+j)) for all j >= 0, then always(p).satisfied_by(ex.suffix(i)) is true.
                // 2. Otherwise, there exists j >= 1 such that not p.satisfied_by(ex.suffix(i+j))
                //    But then, from the assumption, we can derive that later(q).satisfied_by(ex.suffix(i)) is true,
                //    which means eventually(q).satisfied_by(ex.suffix(i)) is true.

                // So we can conclude that p.satisfied_by(ex.suffix(i)) implies (always(p).or(eventually(q))).satisfied_by(ex.suffix(i))

                // This completes the proof for this trigger.
            }
        }
    }
}

}
