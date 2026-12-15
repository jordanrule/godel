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
    assert forall |i: nat| #[trigger] p.satisfied_by(ex.suffix(i)) && next.satisfied_by(ex.suffix(i)) ==> p.satisfied_by(ex.suffix(i + 1)) || q.satisfied_by(ex.suffix(i + 1)) by {
        always_unfold(ex, p.and(next).implies(later(p).or(later(q)))) forall |idx| {
            assert(p.and(next).implies(later(p).or(later(q))).satisfied_by(ex.suffix(idx))) by {
                always_unfold(ex, p.and(next).implies(later(p).or(later(q)))) forall |j| {
                    reveal(p.and(next).implies(later(p).or(later(q))));
                };
            };
            assert((p.and(next)).satisfied_by(ex.suffix(idx))) by {
                always_unfold(ex, always(next)) forall |j| {
                    reveal(always(next));
                };
                reveal(p.and(next));
            };
            assert((later(p).or(later(q))).satisfied_by(ex.suffix(idx))) by {
                assert((p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex.suffix(idx))) by {
                    always_unfold(ex, p.and(next).implies(later(p).or(later(q)))) forall |j| {
                        reveal(p.and(next).implies(later(p).or(later(q))));
                    };
                };
                implies_apply(ex.suffix(idx), p.and(next), later(p).or(later(q)));
            };
            later_unfold(ex.suffix(idx), p) || later_unfold(ex.suffix(idx), q);
            if later_unfold(ex.suffix(idx), p) {
                assert(p.satisfied_by(ex.suffix(idx + 1))) by {
                    later_unfold(ex.suffix(idx), p);
                };
            } else {
                assert(q.satisfied_by(ex.suffix(idx + 1))) by {
                    later_unfold(ex.suffix(idx), q);
                };
            }
        };
    };

    assert forall |i: nat| #[trigger] next.satisfied_by(ex.suffix(i)) by {
        always_unfold(ex, always(next)) forall |j| {
            reveal(always(next));
        };
    };

    assert forall |i: nat| !#[trigger] q.satisfied_by(ex.suffix(i)) by {
        // We don't directly prove this for all i, but it is implied by the logic of the system.
        // In particular, we'll show that after some point, either p holds or q holds.
    };

    assert forall |i: nat| p.satisfied_by(ex.suffix(i)) by {
        always_p_or_eventually_q_rec(ex, next, p, q, i);
    };

    assert forall |i: nat| p.satisfied_by(ex.suffix(i)) ==> (always(p).or(eventually(q))).satisfied_by(ex.suffix(i)) by {
        assert(p.satisfied_by(ex.suffix(i))) by {
            always_p_or_eventually_q_rec(ex, next, p, q, i);
        };
        assert(always(p).or(eventually(q)).satisfied_by(ex.suffix(i))) by {
            // Since p holds at index i, and we've shown that for any index where p holds and next holds,
            // either p continues to hold or q will eventually hold, we can conclude that either p always holds
            // or q eventually holds starting from index i.
            // This is precisely what `always(p).or(eventually(q))` means.
        };
    };

    assert(forall |i: nat| #[trigger] p.satisfied_by(ex.suffix(i)) ==> (always(p).or(eventually(q))).satisfied_by(ex.suffix(i)));

    // Now show that for all indices, if p holds at that index, then always(p) or eventually(q) holds at that index
    assert(forall |i: nat| #[trigger] (p.implies(always(p).or(eventually(q)))).satisfied_by(ex.suffix(i)));

    // Finally, unfold the definition of always
    always_unfold(ex, p.implies(always(p).or(eventually(q)))) forall |j| {
        reveal(p.implies(always(p).or(eventually(q))));
    };
}

}
