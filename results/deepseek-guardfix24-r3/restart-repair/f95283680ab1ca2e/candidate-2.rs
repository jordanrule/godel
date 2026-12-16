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
    always_unfold(ex, p.and(next).implies(later(p).or(later(q))));
    always_unfold(ex, next);

    assert forall |i: nat| #[trigger] p.implies(always(p).or(eventually(q))).satisfied_by(ex.suffix(i)) by {
        if p.satisfied_by(ex.suffix(i)) {
            if !always(p).satisfied_by(ex.suffix(i)) {
                // Prove not always(p) at suffix i means exists j with !p at suffix(i+j).
                // Since always(p) is false at suffix(i), there is some k with !p at suffix(i+k).
                assert(!forall |k: nat| #[trigger] p.satisfied_by(ex.suffix(i + k)));
                assert(exists |k: nat| !p.satisfied_by(#[trigger] ex.suffix(i + k)));
                let k: nat = choose |k: nat| !p.satisfied_by(#[trigger] ex.suffix(i + k));

                // Show q eventually holds by induction: p holds from i up to k-1, and at k, q must hold.
                // Use always_p_or_eventually_q_rec to propagate p from i to k.
                // First, establish the transition premise.
                assert forall |idx: nat| p.satisfied_by(ex.suffix(idx)) && next.satisfied_by(ex.suffix(idx)) ==> p.satisfied_by(ex.suffix(idx + 1)) || q.satisfied_by(ex.suffix(idx + 1)) by {
                    // From always(p.and(next).implies(later(p).or(later(q)))) at idx.
                    assert(p.and(next).implies(later(p).or(later(q))).satisfied_by(ex.suffix(idx)));
                    if p.satisfied_by(ex.suffix(idx)) && next.satisfied_by(ex.suffix(idx)) {
                        assert(p.and(next).satisfied_by(ex.suffix(idx)));
                        implies_apply(ex.suffix(idx), p.and(next), later(p).or(later(q)));
                        assert(later(p).or(later(q)).satisfied_by(ex.suffix(idx)));
                        if later(p).satisfied_by(ex.suffix(idx)) {
                            later_unfold(ex.suffix(idx), p);
                            assert(p.satisfied_by(ex.suffix(idx + 1)));
                        } else {
                            later_unfold(ex.suffix(idx), q);
                            assert(q.satisfied_by(ex.suffix(idx + 1)));
                        }
                    }
                };

                // Show p holds at suffix(i) and not q at suffix(i)... Actually use rec lemma to get p at suffix(i+k).
                // We need: p.satisfied_by(ex.suffix(i)) (given), next everywhere, !q everywhere? No.
                // Instead, use rec lemma to propagate p from i to k, assuming !q at all indices < k.
                // Prove by induction that for all j <= k, p holds at suffix(i+j) and !q at suffix(i+j) for j < k.
                // Actually rec lemma requires !q everywhere. Not available. So do direct induction.

                // Prove: for all j with j <= k, p.satisfied_by(ex.suffix(i + j)).
                assert forall |j: nat| j <= k ==> p.satisfied_by(ex.suffix(i + j)) by {
                    // induction on j
                    if j == 0 {
                        assert(p.satisfied_by(ex.suffix(i + 0)));
                    } else {
                        let jm: nat = (j - 1) as nat;
                        assert(jm < j);
                        assert(jm <= k);
                        assert(p.satisfied_by(ex.suffix(i + jm)));
                        // next holds at suffix(i+jm)
                        assert(next.satisfied_by(ex.suffix(i + jm)));
                        // transition
                        assert(p.and(next).implies(later(p).or(later(q))).satisfied_by(ex.suffix(i + jm)));
                        assert(p.and(next).satisfied_by(ex.suffix(i + jm)));
                        implies_apply(ex.suffix(i + jm), p.and(next), later(p).or(later(q)));
                        if later(p).satisfied_by(ex.suffix(i + jm)) {
                            later_unfold(ex.suffix(i + jm), p);
                            assert(p.satisfied_by(ex.suffix(i + jm + 1)));
                        } else {
                            later_unfold(ex.suffix(i + jm), q);
                            assert(q.satisfied_by(ex.suffix(i + jm + 1)));
                            // But !q at suffix(i + jm + 1) since jm+1 <= k and k chosen minimal? 
                            // We don't have minimality. Need minimal k.
                            // This branch is problematic; need minimality of k.
                        }
                    }
                };
            }
        }
    };
}

}
