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
    assert forall |i: nat| #[trigger] p.implies(always(p).or(eventually(q))).satisfied_by(ex.suffix(i)) by {
        if p.satisfied_by(ex.suffix(i)) {
            // Need: always(p).satisfied_by(ex.suffix(i)) || eventually(q).satisfied_by(ex.suffix(i))
            // Prove by showing p holds at all suffixes of ex.suffix(i), or eventually q.
            // Use the recurrence: for all idx, p(ex.suffix(idx)) && next(ex.suffix(idx)) ==> p(ex.suffix(idx+1)) || q(ex.suffix(idx+1))
            // and next holds everywhere, and if not q anywhere, then p holds everywhere from i.
            let step = always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex);
            always_unfold(ex, p.and(next).implies(later(p).or(later(q))));
            always_unfold(ex, next);
            if exists |j: nat| q.satisfied_by(#[trigger] ex.suffix(j)) {
                // then eventually q holds at suffix(i) via witness j - i if j >= i, or i if j < i? Need suffix(i) semantics.
                // eventually(q).satisfied_by(ex.suffix(i)) means exists k: q.satisfied_by(ex.suffix(i).suffix(k)) = q(ex.suffix(i+k)).
                let j = choose |j: nat| q.satisfied_by(#[trigger] ex.suffix(j));
                if j >= i {
                    assert(q.satisfied_by(ex.suffix(i).suffix((j - i) as nat)));
                    assert(eventually(q).satisfied_by(ex.suffix(i)));
                } else {
                    // q already happened before i; doesn't directly give eventually at i.
                    // But we can still show p holds forever from i, since q never holds at >= i.
                    // Wait, q could hold at j < i but not after. Then need always(p) at suffix(i).
                    // Show by induction using always_p_or_eventually_q_rec with not q for all idx >= i.
                    // Actually the rec lemma requires !q for all idx, not just >= i. Hmm.
                    // Instead, prove always(p).satisfied_by(ex.suffix(i)) directly.
                    // We know for all idx >= i: if !q at idx, then p propagates.
                    // Let's use the rec lemma on ex.suffix(i) with q' = q? But !q not guaranteed.
                    // Alternative: prove directly via forall k, p(ex.suffix(i+k)).
                    assert forall |k: nat| p.satisfied_by(#[trigger] ex.suffix(i + k)) by {
                        // induction on k
                        if k == 0 {
                            // p(ex.suffix(i)) given
                        } else {
                            // p(ex.suffix(i+k-1)) && next(ex.suffix(i+k-1)) ==> p(ex.suffix(i+k)) || q(ex.suffix(i+k))
                            // If q(ex.suffix(i+k)), then j >= i+k > i, contradicting j < i.
                            // Wait, j was chosen as some witness, not all. Need: no q at >= i.
                            // We don't know that. So this branch is wrong.
                        }
                    }
                    // This case analysis is getting complicated; instead prove the disjunction directly.
                    // If there exists q at >= i, then eventually(q) at suffix(i). Otherwise no q at >= i, so p propagates.
                    if exists |k: nat| q.satisfied_by(#[trigger] ex.suffix(i + k)) {
                        let k = choose |k: nat| q.satisfied_by(#[trigger] ex.suffix(i + k));
                        assert(q.satisfied_by(ex.suffix(i).suffix(k)));
                        assert(eventually(q).satisfied_by(ex.suffix(i)));
                    } else {
                        // no q at >= i; prove p holds at all >= i by induction
                        assert forall |k: nat| p.satisfied_by(#[trigger] ex.suffix(i + k)) by {
                            if k > 0 {
                                // p at i+k-1, next at i+k-1, so p at i+k or q at i+k; q impossible
                                assert(p.satisfied_by(ex.suffix(i + (k - 1) as nat)));
                                assert(next.satisfied_by(ex.suffix(i + (k - 1) as nat)));
                                // instantiate step at idx = i + k - 1
                                assert((p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex.suffix(i + (k - 1) as nat)));
                                implies_apply(ex.suffix(i + (k - 1) as nat), p.and(next), later(p).or(later(q)));
                                assert((later(p).or(later(q))).satisfied_by(ex.suffix(i + (k - 1) as nat)));
                                // later(p) at suffix(i+k-1) means p at suffix(i+k-1).suffix(1) = suffix(i+k)
                                // later(q) at suffix(i+k-1) means q at suffix(i+k), impossible
                                if later(q).satisfied_by(ex.suffix(i + (k - 1) as nat)) {
                                    later_unfold(ex.suffix(i + (k - 1) as nat), q);
                                    assert(q.satisfied_by(ex.suffix(i + k)));
                                    assert(false);
                                }
                                later_unfold(ex.suffix(i + (k - 1) as nat), p);
                                assert(p.satisfied_by(ex.suffix(i + k)));
                            }
                        };
                        assert(always(p).satisfied_by(ex.suffix(i)));
                    }
                }
            } else {
                // no q anywhere; p propagates from i forever
                assert forall |k: nat| p.satisfied_by(#[trigger] ex.suffix(i + k)) by {
                    if k > 0 {
                        assert(p.satisfied_by(ex.suffix(i + (k - 1) as nat)));
                        assert(next.satisfied_by(ex.suffix(i + (k - 1) as nat)));
                        assert((p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex.suffix(i + (k - 1) as nat)));
                        implies_apply(ex.suffix(i + (k - 1) as nat), p.and(next), later(p).or(later(q)));
                        assert((later(p).or(later(q))).satisfied_by(ex.suffix(i + (k - 1) as nat)));
                        if later(q).satisfied_by(ex.suffix(i + (k - 1) as nat)) {
                            later_unfold(ex.suffix(i + (k - 1) as nat), q);
                            assert(q.satisfied_by(ex.suffix(i + k)));
                            assert(false);
                        }
                        later_unfold(ex.suffix(i + (k - 1) as nat), p);
                        assert(p.satisfied_by(ex.suffix(i + k)));
                    }
                };
                assert(always(p).satisfied_by(ex.suffix(i)));
            }
        }
    };
    assert(always(p.implies(always(p).or(eventually(q)))).satisfied_by(ex));
}

}
