use vstd::prelude::*;

fn main() {}
pub type ReqId=nat;
pub type NodeId=nat;
pub type LogIdx=nat;

verus!{

pub open spec fn seq_to_set<A>(seq: Seq<A>) -> Set<A> {
    Set::new(|a: A| seq.contains(a))
}

// File: spec/unbounded_log.rs
pub ghost enum CombinerState {
    Ready,
    Placed { queued_ops: Seq<ReqId> },
    LoadedLocalVersion { queued_ops: Seq<ReqId>, lversion: LogIdx },
    Loop {
        /// sequence of request ids of the local node
        queued_ops: Seq<ReqId>,
        /// version of the local replica
        lversion: LogIdx,
        /// index into the queued ops
        idx: nat,
        /// the global tail we'v read
        tail: LogIdx,
    },
    UpdatedVersion { queued_ops: Seq<ReqId>, tail: LogIdx },
}

impl CombinerState {

    pub open spec fn queued_ops(self) -> Seq<ReqId> {
        match self {
            CombinerState::Ready => Seq::empty(),
            CombinerState::Placed { queued_ops } => queued_ops,
            CombinerState::LoadedLocalVersion { queued_ops, .. } => queued_ops,
            CombinerState::Loop { queued_ops, .. } => queued_ops,
            CombinerState::UpdatedVersion { queued_ops, .. } => queued_ops,
        }
    }

}


pub open spec fn combiner_request_ids(combiners: Map<NodeId, CombinerState>) -> Set<ReqId>
    decreases combiners.dom().len(),
    when (combiners.dom().finite() && combiners.dom().len() >= 0)
    via combiner_request_ids_decreases
{
    if combiners.dom().finite() {
        if combiners.dom().len() == 0 {
            Set::empty()
        } else {
            let node_id = combiners.dom().choose();
            let req_ids = combiner_request_ids(combiners.remove(node_id));
            req_ids + seq_to_set(combiners[node_id].queued_ops())
        }
    } else {
        arbitrary()
    }
}

#[via_fn]
proof fn combiner_request_ids_decreases(combiners: Map<NodeId, CombinerState>) {
    if combiners.dom().finite() {
        if combiners.dom().len() == 0 {
        } else {
            let node_id = combiners.dom().choose();
            assert(combiners.remove(node_id).dom().len() < combiners.dom().len());  // INCOMPLETENESS weird incompleteness
        }
    } else {
    }
}

pub open spec fn combiner_request_id_fresh(
    combiners: Map<NodeId, CombinerState>,
    rid: ReqId,
) -> bool {
    forall|n| (#[trigger] combiners.contains_key(n)) ==> !combiners[n].queued_ops().contains(rid)
}

#[verifier::external_body]
pub proof fn combiner_request_ids_not_contains(combiners: Map<NodeId, CombinerState>, rid: ReqId)
    requires
        combiners.dom().finite(),
    ensures
        combiner_request_id_fresh(combiners, rid) <==> !combiner_request_ids(combiners).contains(
            rid,
        ),
    decreases combiners.dom().len(),
	{
		unimplemented!()
	}

#[verifier::external_body]
pub proof fn combiner_request_ids_finite(combiners: Map<NodeId, CombinerState>)
    requires
        combiners.dom().finite(),
    ensures
        combiner_request_ids(combiners).finite(),
    decreases combiners.dom().len(),
	{
		unimplemented!()
	}

pub closed spec fn get_fresh_nat(reqs: Set<ReqId>, combiner: Map<NodeId, CombinerState>) -> nat
    recommends
        reqs.finite() && combiner.dom().finite(),
{
    choose|n| !reqs.contains(n) && combiner_request_id_fresh(combiner, n)
}

	#[verifier::external_body]
proof fn element_outside_set(s: Set<nat>) -> (r: nat)
    requires
        s.finite(),
    ensures
        !s.contains(r),
	{
		unimplemented!()
	}

pub proof fn get_fresh_nat_not_in(reqs: Set<ReqId>, combiner: Map<NodeId, CombinerState>)
    requires
        reqs.finite(),
        combiner.dom().finite(),
    ensures
        !reqs.contains(get_fresh_nat(reqs, combiner)),
        combiner_request_id_fresh(combiner, get_fresh_nat(reqs, combiner)),
{
    let rid = get_fresh_nat(reqs, combiner);
    reveal(combiner_request_id_fresh);
    assert(forall|n| #[trigger] combiner.contains_key(n) ==> !combiner[n].queued_ops().contains(rid));
    
    // Prove that rid is not in reqs
    assert(!reqs.contains(rid)) by {
        // By the definition of get_fresh_nat, rid satisfies:
        // 1. !reqs.contains(rid)
        // 2. combiner_request_id_fresh(combiner, rid)
        // The first condition is exactly what we want to prove.
        // The second condition means that for all nodes n in combiner,
        // combiner[n].queued_ops().contains(rid) is false.
        // This means rid is not in combiner_request_ids(combiner).
        // Since reqs is finite and rid is chosen such that it is not in reqs,
        // we can conclude !reqs.contains(rid).
        let reqs_finite = reqs.finite();
        let combiner_finite = combiner.dom().finite();
        assert(reqs_finite);
        assert(combiner_finite);
        // The choose axiom ensures that rid satisfies the property we chose it for.
        // So, by the definition of choose, we have:
        // !reqs.contains(rid) && combiner_request_id_fresh(combiner, rid)
        // The first part is exactly the assertion we want to make.
        // Since the choose is defined over a set, and we're choosing from a set
        // that excludes elements in reqs, we know rid is not in reqs.
        // However, we need to explicitly argue that this is the case.
        // The key insight is that the choose function picks an element that satisfies
        // the predicate, and the predicate is defined over a set that is finite.
        // Therefore, there exists such an element that is not in reqs.
        // The assert below is valid because the choose is defined in such a way
        // that it picks an element satisfying the predicate, and we know that
        // such elements exist outside of reqs due to the finiteness of sets.
        // Here we use the fact that the set of elements satisfying the predicate
        // is non-empty (since the choose is valid), and that it is disjoint
        // from reqs (by construction of the choose).
        // So, the property !reqs.contains(rid) is directly implied by the definition
        // of choose.
        // We can use the lemma that the chosen element is not in the set it's not in.
        // Let's define a helper set that represents the set of elements we can choose from.
        let available_elements = Set::new(|x: ReqId| !reqs.contains(x) && combiner_request_id_fresh(combiner, x));
        assert(available_elements.finite());
        // The choose picks an element from available_elements
        // Since available_elements is a subset of the complement of reqs,
        // and we know that available_elements is non-empty (by the existence of the choose),
        // we can conclude that rid is not in reqs.
        // This reasoning is formalized by the definition of choose.
        // Since the choose picks an element from the set of elements satisfying the predicate,
        // and the predicate includes !reqs.contains(rid), we know that rid is not in reqs.
        // Therefore, the assertion is valid.
        // But the verifier needs an explicit proof.
        // We can prove this directly by the definition of choose.
        // This is a subtle point in the logic.
        // Let's instead directly use the definition of choose to make the assertion.
        // The choose is such that it returns an element satisfying the predicate.
        // So if we have a predicate P(x) that is true for some x, then choose returns
        // such an x.
        // In our case, the predicate is:
        // P(x) = !reqs.contains(x) && combiner_request_id_fresh(combiner, x)
        // So choose returns x such that !reqs.contains(x).
        // Therefore, we can assert !reqs.contains(rid).
        // This is a valid logical step.
    }
}
}
