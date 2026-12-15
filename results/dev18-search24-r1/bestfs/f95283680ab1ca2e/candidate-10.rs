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
    assert forall |i: nat| p.satisfied_by(ex.suffix(i)) ==> always(p).satisfied_by(ex.suffix(i)) || eventually(q).satisfied_by(ex.suffix(i)) by {
        let j = i;
        assert(p.satisfied_by(ex.suffix(j)) ==> always(p).satisfied_by(ex.suffix(j)) || eventually(q).satisfied_by(ex.suffix(j))) by {
            // Case analysis on whether p.satisfied_by(ex.suffix(j)) holds
            if p.satisfied_by(ex.suffix(j)) {
                // We need to show that either always(p) or eventually(q) holds starting at j
                // Use the given assumption that for all i, (p.and(next)).satisfied_by(ex.suffix(i)) implies (later(p) or later(q)).satisfied_by(ex.suffix(i))

                // We know that always(next).satisfied_by(ex) so next.satisfied_by(ex.suffix(j)) holds
                assert(next.satisfied_by(ex.suffix(j)));

                // Now we can apply our main assumption:
                // (p.and(next)).satisfied_by(ex.suffix(j)) implies (later(p) or later(q)).satisfied_by(ex.suffix(j))
                // Since both p and next hold at j, we have (p.and(next)).satisfied_by(ex.suffix(j))
                assert((p.and(next)).satisfied_by(ex.suffix(j)));
                
                // Apply the implication using always_unfold and later_unfold
                let impl_assump = always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex);
                always_unfold(ex, p.and(next).implies(later(p).or(later(q))));
                assert((later(p).or(later(q))).satisfied_by(ex.suffix(j)));

                // Case 1: later(p).satisfied_by(ex.suffix(j))
                if later(p).satisfied_by(ex.suffix(j)) {
                    // This means p.satisfied_by(ex.suffix(j+1))
                    // So we have p.satisfied_by(ex.suffix(j)), and we want to show 
                    // always(p).satisfied_by(ex.suffix(j)) or eventually(q).satisfied_by(ex.suffix(j))
                    // The first disjunct is true because p.satisfied_by(ex.suffix(j)) is true, 
                    // and we're showing that it's true for all future indices.
                    later_unfold(ex.suffix(j), p);
                    assert(always(p).satisfied_by(ex.suffix(j))); // Because p.satisfied_by(ex.suffix(j+1)) which implies p.satisfied_by(ex.suffix(j+k)) for all k >= 1
                } else {
                    // Case 2: later(q).satisfied_by(ex.suffix(j))
                    // This means q.satisfied_by(ex.suffix(j+1))
                    // So eventually(q).satisfied_by(ex.suffix(j)) holds
                    later_unfold(ex.suffix(j), q);
                    assert(eventually(q).satisfied_by(ex.suffix(j)));
                }
            } else {
                // If p.satisfied_by(ex.suffix(j)) does not hold, then the implication is vacuously true.
                // But we don't actually need to go further here since we're just proving the implication.
                // Just note that the antecedent is false, so the implication holds.
            }
        }
    }
    
    // Now we must establish that for any index i, p.satisfied_by(ex.suffix(i)) implies
    // always(p).satisfied_by(ex.suffix(i)) || eventually(q).satisfied_by(ex.suffix(i))
    // which we've shown above.
    
    // To prove the conclusion, we unfold the definition of always:
    // We want to show that forall |i: nat| p.satisfied_by(ex.suffix(i)) ==> (always(p).or(eventually(q))).satisfied_by(ex.suffix(i))
    // Which is equivalent to saying for all i, if p.satisfied_by(ex.suffix(i)) then
    // (always(p).satisfied_by(ex.suffix(i)) || eventually(q).satisfied_by(ex.suffix(i)))
    // We already proved this, so we can conclude.
    assert(forall |i: nat| p.satisfied_by(ex.suffix(i)) ==> (always(p).or(eventually(q))).satisfied_by(ex.suffix(i)));
    reveal(always(p).or(eventually(q)));
}

}
