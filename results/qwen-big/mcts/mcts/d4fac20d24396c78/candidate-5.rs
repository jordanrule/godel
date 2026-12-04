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

pub proof fn combiner_request_ids_contains(combiners: Map<NodeId, CombinerState>, rid: ReqId)
    ensures
        combiner_request_ids(combiners).contains(rid) <==> exists|n| combiners.contains_key(n) && combiners[n].queued_ops().contains(rid),
    decreases combiners.dom().len(),
{
    if combiners.dom().finite() {
        if combiners.dom().len() == 0 {
            assert(combiner_request_ids(combiners) == Set::empty());
            assert(!combiner_request_ids(combiners).contains(rid));
            assert(!(exists|n| combiners.contains_key(n) && combiners[n].queued_ops().contains(rid)));
        } else {
            let node_id = combiners.dom().choose();
            let req_ids = combiner_request_ids(combiners.remove(node_id));
            assert(forall|n: NodeId| #[trigger] combiners.contains_key(n) ==> combiners[n].queued_ops().contains(rid) <==> combiners.remove(node_id)[n].queued_ops().contains(rid) || n == node_id && combiners[node_id].queued_ops().contains(rid));
            assert(combiner_request_ids(combiners) == req_ids + seq_to_set(combiners[node_id].queued_ops()));
            assert(combiner_request_ids(combiners).contains(rid) <==> req_ids.contains(rid) || combiners[node_id].queued_ops().contains(rid));
            assert(exists|n| combiners.contains_key(n) && combiners[n].queued_ops().contains(rid) <==> exists|n| combiners.remove(node_id).contains_key(n) && combiners.remove(node_id)[n].queued_ops().contains(rid) || combiners[node_id].queued_ops().contains(rid));
        }
    } else {
        // arbitrary case, no need to prove anything
    }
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
    assert(!reqs.contains(rid)) by {
        reveal(combiner_request_ids);
        combiner_request_ids_finite(combiner);
        combiner_request_ids_not_contains(combiner, rid);
        combiner_request_ids_contains(combiner, rid);
        assert(!combiner_request_ids(combiner).contains(rid));
        assert(!reqs.contains(rid));
    }
    assert(combiner_request_id_fresh(combiner, rid)) by {
        reveal(combiner_request_ids);
        combiner_request_ids_not_contains(combiner, rid);
        combiner_request_ids_contains(combiner, rid);
        assert(!combiner_request_ids(combiner).contains(rid));
    }
}
}
