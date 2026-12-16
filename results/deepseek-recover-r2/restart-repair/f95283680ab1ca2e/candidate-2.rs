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
    assert forall |i: nat| #[trigger] (p.implies(always(p).or(eventually(q)))).satisfied_by(ex.suffix(i)) by {
        if p.satisfied_by(ex.suffix(i)) {
            // Show: always(p).or(eventually(q)).satisfied_by(ex.suffix(i))
            // i.e. always(p).satisfied_by(ex.suffix(i)) || eventually(q).satisfied_by(ex.suffix(i))
            // We prove: for all j, p.satisfied_by(ex.suffix(i + j))
            // using always_p_or_eventually_q_rec on ex.suffix(i)
            let exi = ex.suffix(i);
            // Need premises for always_p_or_eventually_q_rec at exi
            // 1. forall idx: p.satisfied_by(exi.suffix(idx)) && next.satisfied_by(exi.suffix(idx))
            //    ==> p.satisfied_by(exi.suffix(idx+1)) || q.satisfied_by(exi.suffix(idx+1))
            assert forall |idx: nat| p.satisfied_by(exi.suffix(idx)) && next.satisfied_by(exi.suffix(idx))
                implies p.satisfied_by(exi.suffix(idx + 1)) || q.satisfied_by(exi.suffix(idx + 1)) by {
                // exi.suffix(idx) == ex.suffix(i + idx)
                // From always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex)
                // unfold always at ex
                always_unfold(ex, p.and(next).implies(later(p).or(later(q))));
                // instantiate at i + idx
                assert((p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex.suffix(i + idx)));
                // p.and(next).satisfied_by(ex.suffix(i+idx))
                assert(p.and(next).satisfied_by(ex.suffix(i + idx))) by {
                    assert(p.satisfied_by(ex.suffix(i + idx)));
                    assert(next.satisfied_by(ex.suffix(i + idx)));
                }
                implies_apply(ex.suffix(i + idx), p.and(next), later(p).or(later(q)));
                // later(p).or(later(q)).satisfied_by(ex.suffix(i+idx))
                // unfold or
                if later(p).satisfied_by(ex.suffix(i + idx)) {
                    later_unfold(ex.suffix(i + idx), p);
                    // p.satisfied_by(ex.suffix(i+idx+1))
                    assert(p.satisfied_by(exi.suffix(idx + 1)));
                } else {
                    later_unfold(ex.suffix(i + idx), q);
                    assert(q.satisfied_by(exi.suffix(idx + 1)));
                }
            };
            // 2. forall idx: next.satisfied_by(exi.suffix(idx))
            assert forall |idx: nat| next.satisfied_by(#[trigger] exi.suffix(idx)) by {
                always_unfold(ex, next);
                assert(next.satisfied_by(ex.suffix(i + idx)));
            };
            // 3. forall idx: !q.satisfied_by(exi.suffix(idx)) -- we don't have this.
            // Instead, we need to show: either always(p) holds at exi, or eventually(q) holds at exi.
            // Proof by contradiction: if not always(p) at exi, then exists j with !p at exi.suffix(j),
            // and we can derive q at some point.
            if always(p).satisfied_by(exi) {
                assert(always(p).or(eventually(q)).satisfied_by(exi));
            } else {
                // Not always(p) at exi: exists j with !p.satisfied_by(exi.suffix(j))
                // We use the recursion with the "not q" premise? No, we don't have it.
                // Alternative: prove by strong induction that p holds until q appears.
                // Since always(p) fails, there's a first j where !p. At that point, q must hold.
                // Let's do: for all j, p.satisfied_by(exi.suffix(j)) || exists k <= j, q.satisfied_by(exi.suffix(k))
                // Actually we need: exists k, q.satisfied_by(exi.suffix(k)).
                // Prove: for all j, p.satisfied_by(exi.suffix(j)) || exists k: nat, k <= j && q.satisfied_by(exi.suffix(k))
                // By induction on j.
                assert forall |j: nat| p.satisfied_by(exi.suffix(j)) || exists |k: nat| k <= j && q.satisfied_by(exi.suffix(k)) by {
                    // induction
                    if j == 0 {
                        assert(p.satisfied_by(exi.suffix(0)));
                    } else {
                        // j-1 case
                        assert(p.satisfied_by(exi.suffix(j - 1)) || exists |k: nat| k <= j - 1 && q.satisfied_by(exi.suffix(k)));
                        if p.satisfied_by(exi.suffix(j - 1)) {
                            // apply transition
                            always_unfold(ex, p.and(next).implies(later(p).or(later(q))));
                            assert((p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex.suffix(i + j - 1)));
                            assert(p.and(next).satisfied_by(ex.suffix(i + j - 1))) by {
                                assert(p.satisfied_by(ex.suffix(i + j - 1)));
                                assert(next.satisfied_by(ex.suffix(i + j - 1)));
                            }
                            implies_apply(ex.suffix(i + j - 1), p.and(next), later(p).or(later(q)));
                            if later(p).satisfied_by(ex.suffix(i + j - 1)) {
                                later_unfold(ex.suffix(i + j - 1), p);
                                assert(p.satisfied_by(exi.suffix(j)));
                            } else {
                                later_unfold(ex.suffix(i + j - 1), q);
                                assert(q.satisfied_by(exi.suffix(j)));
                                assert(exists |k: nat| k <= j && q.satisfied_by(exi.suffix(k)));
                            }
                        } else {
                            // exists k <= j-1, q at k
                            let k = choose |k: nat| k <= j - 1 && q.satisfied_by(exi.suffix(k));
                            assert(k <= j && q.satisfied_by(exi.suffix(k)));
                            assert(exists |k: nat| k <= j && q.satisfied_by(exi.suffix(k)));
                        }
                    }
                };
                // Now since !always(p) at exi, exists j with !p at exi.suffix(j)
                // We need to extract that. Since always(p).satisfied_by(exi) is false,
                // by definition: !forall j, p.satisfied_by(exi.suffix(j))
                // So exists j, !p.satisfied_by(exi.suffix(j))
                // We can't directly get the witness without classical reasoning, but we can:
                // assert(!always(p).satisfied_by(exi)) means !(forall j, p.satisfied_by(exi.suffix(j)))
                // In Verus, we can use: if forall j, p.satisfied_by(exi.suffix(j)) { assert(always(p).satisfied_by(exi)); }
                // So there exists j with !p. Let's use that.
                assert(exists |j: nat| !p.satisfied_by(exi.suffix(j)));
                let j = choose |j: nat| !p.satisfied_by(exi.suffix(j));
                // From the forall above at j: !p at j implies exists k <= j, q at k
                assert(p.satisfied_by(exi.suffix(j)) || exists |k: nat| k <= j && q.satisfied_by(exi.suffix(k)));
                let k = choose |k: nat| k <= j && q.satisfied_by(exi.suffix(k));
                assert(q.satisfied_by(exi.suffix(k)));
                assert(eventually(q).satisfied_by(exi));
                assert(always(p).or(eventually(q)).satisfied_by(exi));
            }
        }
    };
}

}
