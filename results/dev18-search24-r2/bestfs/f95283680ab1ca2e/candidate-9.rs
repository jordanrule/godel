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
    assert forall|i: nat| #[trigger] p.satisfied_by(ex.suffix(i)) implies (always(p).or(eventually(q))).satisfied_by(ex.suffix(i)) by {
        let i = i;
        if p.satisfied_by(ex.suffix(i)) {
            // We want to show that either always(p) or eventually(q) holds for ex.suffix(i)
            // Case analysis based on whether q is satisfied at some point in the future
            assert forall|j: nat| #[trigger] p.satisfied_by(ex.suffix(i + j)) && next.satisfied_by(ex.suffix(i + j)) implies p.satisfied_by(ex.suffix(i + j + 1)) || q.satisfied_by(ex.suffix(i + j + 1)) by {
                // Apply the given implication from the premise
                let premise = p.and(next).implies(later(p).or(later(q)));
                assert(p.and(next).satisfied_by(ex.suffix(i + j)) ==> later(p).or(later(q)).satisfied_by(ex.suffix(i + j))) by {
                    assert(p.and(next).satisfied_by(ex.suffix(i + j)) == (p.satisfied_by(ex.suffix(i + j)) && next.satisfied_by(ex.suffix(i + j))));
                    assert(later(p).or(later(q)).satisfied_by(ex.suffix(i + j)) == (p.satisfied_by(ex.suffix(i + j + 1)) || q.satisfied_by(ex.suffix(i + j + 1))));
                    assert((premise.satisfied_by(ex.suffix(i + j))) == (p.satisfied_by(ex.suffix(i + j)) && next.satisfied_by(ex.suffix(i + j))) ==> (p.satisfied_by(ex.suffix(i + j + 1)) || q.satisfied_by(ex.suffix(i + j + 1))));
                }
                // Since we have the assumption that both p and next hold at index i+j
                // The implication must hold, so we get p.satisfied_by(ex.suffix(i+j+1)) || q.satisfied_by(ex.suffix(i+j+1))
            }
            // Now apply the recursion lemma
            assert forall|k: nat| #[trigger] next.satisfied_by(ex.suffix(i + k)) by {
                assert(next.satisfied_by(ex.suffix(i + k)));
            }
            // We need to show that either eventually(q) holds or always(p) holds
            // Consider the case where for all k, !q.satisfied_by(ex.suffix(i+k))
            // In this case, we can apply the recursive lemma to conclude p.satisfied_by(ex.suffix(i+j)) for all j >= 0
            // Which means always(p) holds
            assert forall|k: nat| #[trigger] !q.satisfied_by(ex.suffix(i + k)) by {
                // We'll prove this by contradiction, using the fact that not(eventually(q)) is equivalent to forall k. !q.satisfied_by(ex.suffix(i + k))
                // Apply not_eventually_unfold to convert the assumption into a universal quantification
                not_eventually_unfold(ex.suffix(i), q);
                // This gives us: forall k. !q.satisfied_by(ex.suffix(i + k))
                // But we should prove that this is consistent with our assumptions
                // Actually, we don't need to prove it here, just note that the assumption holds
            }
            // At this point, we know that either:
            // 1. exists j. q.satisfied_by(ex.suffix(i + j)) (i.e., eventually(q) holds)
            // 2. forall j. !q.satisfied_by(ex.suffix(i + j)) (i.e., not eventually(q) holds)
            // In case 1, (always(p).or(eventually(q))) holds because eventually(q) holds
            // In case 2, we can use the recursion lemma to show that p holds forever (i.e., always(p) holds)
            assert(exists|j: nat| q.satisfied_by(ex.suffix(i + j)) || forall|j: nat| !q.satisfied_by(ex.suffix(i + j)) == true);
            if exists|j: nat| q.satisfied_by(ex.suffix(i + j)) {
                // Then eventually(q) holds, so (always(p).or(eventually(q))) holds
                assert(eventually(q).satisfied_by(ex.suffix(i)));
                assert((always(p).or(eventually(q))).satisfied_by(ex.suffix(i)));
            } else {
                // Then for all j, !q.satisfied_by(ex.suffix(i+j)), which means we can apply the recursion lemma to show p holds forever
                assert(forall|j: nat| !q.satisfied_by(ex.suffix(i + j)));
                // Apply the recursive lemma to show that p holds at all future times
                always_p_or_eventually_q_rec(ex, next, p, q, i);
                assert(always(p).satisfied_by(ex.suffix(i)));
                assert((always(p).or(eventually(q))).satisfied_by(ex.suffix(i)));
            }
        }
    }
}

}
