use vstd::prelude::*;

fn main() {}
pub type ReqId=nat;
pub type NodeId=nat;
pub type LogIdx=nat;

verus!{

pub trait Dispatch: Sized {
    /// Type of a read-only operation. Operations of this type do not mutate the data structure.
    type ReadOperation: Sized;

    /// Type of a write operation. Operations of this type may mutate the data structure.
    /// Write operations are sent between replicas.
    type WriteOperation: Sized + Send;

    /// Type of the response of either a read or write operation.
    type Response: Sized;

    /// Type of the view of the data structure for specs and proofs.
    type View;
}

// File: spec/types.rs
/// This represents an entry in the abstract log
pub tracked struct LogEntry<DT: Dispatch> {
    pub op: DT::WriteOperation,
    pub node_id: NodeId,
}


// File: spec/unbounded_log.rs
pub ghost enum UpdateState<DT: Dispatch> {
    /// upated request has entered the system
    Init { op: DT::WriteOperation },
    /// update has been placed into the log
    Placed { op: DT::WriteOperation, idx: LogIdx },
    /// the update has been applied to the data structure
    Applied { ret: DT::Response, idx: LogIdx },
    /// the update is ready to be returned
    Done { ret: DT::Response, idx: LogIdx },
}

/// the log contains all entries up to, but not including the provided end
pub open spec fn LogContainsEntriesUpToHere<DT: Dispatch>(
    log: Map<LogIdx, LogEntry<DT>>,
    end: LogIdx,
) -> bool {
    forall|i: nat| 0 <= i < end ==> log.contains_key(i)
}

/// predicate that the a range in the log matches the queue of updates
pub open spec fn LogRangeMatchesQueue<DT: Dispatch>(
    queue: Seq<ReqId>,
    log: Map<LogIdx, LogEntry<DT>>,
    queueIndex: nat,
    logIndexLower: LogIdx,
    logIndexUpper: LogIdx,
    nodeId: NodeId,
    updates: Map<ReqId, UpdateState<DT>>,
) -> bool {
    recommends([0 <= queueIndex <= queue.len(), LogContainsEntriesUpToHere(log, logIndexUpper)]);
    decreases_when(logIndexLower <= logIndexUpper);
    decreases(logIndexUpper - logIndexLower);
    // if we hit the end of the log range, we should be at the end of the queue
    &&& (logIndexLower == logIndexUpper ==> queueIndex
        == queue.len())
    // otherwise, we check the log

    &&& (logIndexLower < logIndexUpper ==> {
        &&& log.contains_key(
            logIndexLower,
        )
        // local case: the entry has been written by the local node

        &&& (log.index(logIndexLower).node_id == nodeId ==> {
            // there must be an entry in the queue that matches the log entry
            &&& queueIndex < queue.len()
            &&& updates.contains_key(queue.index(queueIndex as int))
            &&& updates.index(queue.index(queueIndex as int)) is Placed
            &&& updates.index(queue.index(queueIndex as int)).arrow_Placed_idx() == logIndexLower
            &&& LogRangeMatchesQueue(
                queue,
                log,
                queueIndex + 1,
                logIndexLower + 1,
                logIndexUpper,
                nodeId,
                updates,
            )
        })
        // remote case: the entry has been written by the local node, there is nothing to match, recourse

        &&& (log.index(logIndexLower).node_id != nodeId ==> LogRangeMatchesQueue(
            queue,
            log,
            queueIndex,
            logIndexLower + 1,
            logIndexUpper,
            nodeId,
            updates,
        ))
    })
}

proof fn godel_subgoal_0<DT: Dispatch>(
    rid: ReqId,
    updates1: Map<ReqId, UpdateState<DT>>,
    updates2: Map<ReqId, UpdateState<DT>>,
    lo: nat,
    hi: nat,
)
    requires
        updates1.contains_key(rid),
        updates1[rid] is Placed,
        lo <= updates1[rid].arrow_Placed_idx() < hi,
        forall|r: ReqId| #[trigger]
            updates1.contains_key(r) ==> updates1[r] is Placed && lo
                <= updates1[r].arrow_Placed_idx() < hi ==> updates2.contains_key(r)
                && updates2[r] === updates1[r],
    ensures
        updates2.contains_key(rid) && updates2[rid] === updates1[rid],
{
    assert(updates1.contains_key(rid));
    assert(updates1[rid] is Placed && lo <= updates1[rid].arrow_Placed_idx() < hi);
    assert(updates2.contains_key(rid) && updates2[rid] === updates1[rid]);
}

proof fn godel_subgoal_1<DT: Dispatch>(
    updates1: Map<ReqId, UpdateState<DT>>,
    updates2: Map<ReqId, UpdateState<DT>>,
    lo: nat,
    hi: nat,
    lo2: nat,
    hi2: nat,
)
    requires
        lo <= lo2 <= hi2 <= hi,
        forall|r: ReqId| #[trigger] updates1.contains_key(r) ==> updates1[r] is Placed
            && lo <= updates1[r].arrow_Placed_idx() < hi ==> updates2.contains_key(r)
            && updates2[r] === updates1[r],
    ensures
        forall|r: ReqId| #[trigger] updates1.contains_key(r) ==> updates1[r] is Placed
            && lo2 <= updates1[r].arrow_Placed_idx() < hi2 ==> updates2.contains_key(r)
            && updates2[r] === updates1[r],
{
    assert forall|r: ReqId| #[trigger] updates1.contains_key(r) implies
        (updates1[r] is Placed && lo2 <= updates1[r].arrow_Placed_idx() < hi2
            ==> updates2.contains_key(r) && updates2[r] === updates1[r])
    by {
        if updates1.contains_key(r) && updates1[r] is Placed
            && lo2 <= updates1[r].arrow_Placed_idx() < hi2
        {
            assert(lo <= updates1[r].arrow_Placed_idx() < hi);
            assert(updates1[r] is Placed && lo <= updates1[r].arrow_Placed_idx() < hi);
            assert(updates2.contains_key(r) && updates2[r] === updates1[r]);
        }
    };
}

proof fn godel_subgoal_2<DT: Dispatch>(
    queue: Seq<ReqId>,
    log: Map<LogIdx, LogEntry<DT>>,
    queueIndex: nat,
    lo: LogIdx,
    hi: LogIdx,
    nodeId: NodeId,
    updates2: Map<ReqId, UpdateState<DT>>,
)
    requires
        lo < hi,
        0 <= queueIndex < queue.len(),
        log.contains_key(lo),
        log.index(lo).node_id == nodeId,
        updates2.contains_key(queue.index(queueIndex as int)),
        updates2.index(queue.index(queueIndex as int)) is Placed,
        updates2.index(queue.index(queueIndex as int)).arrow_Placed_idx() == lo,
        LogRangeMatchesQueue(
            queue,
            log,
            queueIndex + 1,
            lo + 1,
            hi,
            nodeId,
            updates2,
        ),
    ensures
        LogRangeMatchesQueue(
            queue,
            log,
            queueIndex,
            lo,
            hi,
            nodeId,
            updates2,
        ),
{
    assert(lo < hi);
    assert(log.contains_key(lo));
    assert(log.index(lo).node_id == nodeId);
    assert(queueIndex < queue.len());
    assert(updates2.contains_key(queue.index(queueIndex as int)));
    assert(updates2.index(queue.index(queueIndex as int)) is Placed);
    assert(updates2.index(queue.index(queueIndex as int)).arrow_Placed_idx() == lo);
    assert(LogRangeMatchesQueue(
        queue,
        log,
        queueIndex + 1,
        lo + 1,
        hi,
        nodeId,
        updates2,
    ));
    assert(LogRangeMatchesQueue(
        queue,
        log,
        queueIndex,
        lo,
        hi,
        nodeId,
        updates2,
    ));
}

proof fn godel_subgoal_3<DT: Dispatch>(
    queue: Seq<ReqId>,
    log: Map<LogIdx, LogEntry<DT>>,
    queueIndex: nat,
    lo: LogIdx,
    hi: LogIdx,
    nodeId: NodeId,
    updates2: Map<ReqId, UpdateState<DT>>,
)
    requires
        lo < hi,
        0 <= queueIndex <= queue.len(),
        log.contains_key(lo),
        log.index(lo).node_id != nodeId,
        LogRangeMatchesQueue(
            queue,
            log,
            queueIndex,
            lo + 1,
            hi,
            nodeId,
            updates2,
        ),
    ensures
        LogRangeMatchesQueue(
            queue,
            log,
            queueIndex,
            lo,
            hi,
            nodeId,
            updates2,
        ),
{
    assert(lo < hi);
    assert(0 <= queueIndex <= queue.len());
    assert(log.contains_key(lo));
    assert(log.index(lo).node_id != nodeId);
    assert(LogRangeMatchesQueue(
        queue,
        log,
        queueIndex,
        lo + 1,
        hi,
        nodeId,
        updates2,
    ));
    assert(LogRangeMatchesQueue(
        queue,
        log,
        queueIndex,
        lo,
        hi,
        nodeId,
        updates2,
    ));
}

proof fn godel_subgoal_4<DT: Dispatch>(
    queue: Seq<ReqId>,
    log: Map<LogIdx, LogEntry<DT>>,
    queueIndex: nat,
    lo: LogIdx,
    nodeId: NodeId,
    updates: Map<ReqId, UpdateState<DT>>,
)
    requires
        queueIndex == queue.len(),
    ensures
        LogRangeMatchesQueue(queue, log, queueIndex, lo, lo, nodeId, updates),
{
    assert(queueIndex == queue.len());
    assert(LogRangeMatchesQueue(queue, log, queueIndex, lo, lo, nodeId, updates));
}

proof fn godel_subgoal_5<DT: Dispatch>(
    queue: Seq<ReqId>,
    log: Map<LogIdx, LogEntry<DT>>,
    queueIndex: nat,
    lo: LogIdx,
    hi: LogIdx,
    nodeId: NodeId,
    updates: Map<ReqId, UpdateState<DT>>,
)
    requires
        lo < hi,
        0 <= queueIndex <= queue.len(),
        log.contains_key(lo),
        log.index(lo).node_id == nodeId,
        LogRangeMatchesQueue(queue, log, queueIndex, lo, hi, nodeId, updates),
    ensures
        queueIndex < queue.len(),
        updates.contains_key(queue.index(queueIndex as int)),
        updates.index(queue.index(queueIndex as int)) is Placed,
        updates.index(queue.index(queueIndex as int)).arrow_Placed_idx() == lo,
        LogRangeMatchesQueue(queue, log, queueIndex + 1, lo + 1, hi, nodeId, updates),
{
    assert(lo < hi);
    assert(0 <= queueIndex <= queue.len());
    assert(log.contains_key(lo));
    assert(log.index(lo).node_id == nodeId);
    assert(LogRangeMatchesQueue(queue, log, queueIndex, lo, hi, nodeId, updates));
    assert(queueIndex < queue.len());
    assert(updates.contains_key(queue.index(queueIndex as int)));
    assert(updates.index(queue.index(queueIndex as int)) is Placed);
    assert(updates.index(queue.index(queueIndex as int)).arrow_Placed_idx() == lo);
    assert(LogRangeMatchesQueue(queue, log, queueIndex + 1, lo + 1, hi, nodeId, updates));
}

proof fn godel_subgoal_6<DT: Dispatch>(
    queue: Seq<ReqId>,
    log: Map<LogIdx, LogEntry<DT>>,
    queueIndex: nat,
    lo: LogIdx,
    hi: LogIdx,
    nodeId: NodeId,
    updates: Map<ReqId, UpdateState<DT>>,
)
    requires
        lo < hi,
        0 <= queueIndex <= queue.len(),
        log.contains_key(lo),
        log.index(lo).node_id != nodeId,
        LogRangeMatchesQueue(queue, log, queueIndex, lo, hi, nodeId, updates),
    ensures
        LogRangeMatchesQueue(queue, log, queueIndex, lo + 1, hi, nodeId, updates),
{
    assert(lo < hi);
    assert(0 <= queueIndex <= queue.len());
    assert(log.contains_key(lo));
    assert(log.index(lo).node_id != nodeId);
    assert(LogRangeMatchesQueue(queue, log, queueIndex, lo, hi, nodeId, updates));
    assert(LogRangeMatchesQueue(queue, log, queueIndex, lo + 1, hi, nodeId, updates));
}

proof fn godel_subgoal_7<DT: Dispatch>(
    queue: Seq<ReqId>,
    log: Map<LogIdx, LogEntry<DT>>,
    queueIndex: nat,
    lo: LogIdx,
    hi: LogIdx,
    nodeId: NodeId,
    updates1: Map<ReqId, UpdateState<DT>>,
    updates2: Map<ReqId, UpdateState<DT>>,
)
    requires
        lo < hi,
        0 <= queueIndex < queue.len(),
        log.contains_key(lo),
        log.index(lo).node_id == nodeId,
        LogRangeMatchesQueue(queue, log, queueIndex, lo, hi, nodeId, updates1),
        forall|rid: ReqId| #[trigger]
            updates1.contains_key(rid) ==> updates1[rid] is Placed && lo
                <= updates1[rid].arrow_Placed_idx() < hi ==> updates2.contains_key(rid)
                && updates2[rid] === updates1[rid],
    ensures
        updates2.contains_key(queue.index(queueIndex as int)),
        updates2.index(queue.index(queueIndex as int)) is Placed,
        updates2.index(queue.index(queueIndex as int)).arrow_Placed_idx() == lo,
{
    let rid: ReqId = queue.index(queueIndex as int);
    godel_subgoal_5(queue, log, queueIndex, lo, hi, nodeId, updates1);
    assert(updates1.contains_key(rid));
    assert(updates1.index(rid) is Placed);
    assert(updates1.index(rid).arrow_Placed_idx() == lo);
    assert(lo <= updates1.index(rid).arrow_Placed_idx() < hi);
    godel_subgoal_0(rid, updates1, updates2, lo, hi);
    assert(updates2.contains_key(rid));
    assert(updates2[rid] === updates1[rid]);
    assert(updates2.index(rid) is Placed);
    assert(updates2.index(rid).arrow_Placed_idx() == lo);
}

proof fn godel_subgoal_8<DT: Dispatch>(
    queue: Seq<ReqId>,
    log: Map<LogIdx, LogEntry<DT>>,
    queueIndex: nat,
    lo: LogIdx,
    hi: LogIdx,
    nodeId: NodeId,
    updates1: Map<ReqId, UpdateState<DT>>,
    updates2: Map<ReqId, UpdateState<DT>>,
)
    requires
        lo < hi,
        0 <= queueIndex <= queue.len(),
        log.contains_key(lo),
        log.index(lo).node_id != nodeId,
        LogRangeMatchesQueue(queue, log, queueIndex, lo, hi, nodeId, updates1),
        forall|rid: ReqId| #[trigger]
            updates1.contains_key(rid) ==> updates1[rid] is Placed && lo
                <= updates1[rid].arrow_Placed_idx() < hi ==> updates2.contains_key(rid)
                && updates2[rid] === updates1[rid],
    ensures
        LogRangeMatchesQueue(queue, log, queueIndex, lo + 1, hi, nodeId, updates1),
        forall|rid: ReqId| #[trigger]
            updates1.contains_key(rid) ==> updates1[rid] is Placed && lo + 1
                <= updates1[rid].arrow_Placed_idx() < hi ==> updates2.contains_key(rid)
                && updates2[rid] === updates1[rid],
{
    godel_subgoal_6(queue, log, queueIndex, lo, hi, nodeId, updates1);
    godel_subgoal_1(updates1, updates2, lo, hi, lo + 1, hi);
}

proof fn godel_subgoal_9<DT: Dispatch>(
    queue: Seq<nat>,
    log: Map<nat, LogEntry<DT>>,
    queueIndex: nat,
    logIndexLower: nat,
    logIndexUpper: nat,
    nodeId: nat,
    updates1: Map<ReqId, UpdateState<DT>>,
    updates2: Map<ReqId, UpdateState<DT>>,
)
    requires
        0 <= queueIndex <= queue.len(),
        logIndexLower <= logIndexUpper,
        LogRangeMatchesQueue(
            queue,
            log,
            queueIndex,
            logIndexLower,
            logIndexUpper,
            nodeId,
            updates1,
        ),
        forall|rid: ReqId| #[trigger]
            updates1.contains_key(rid) ==> updates1[rid] is Placed && logIndexLower
                <= updates1[rid].arrow_Placed_idx() < logIndexUpper ==> updates2.contains_key(rid)
                && updates2[rid] === updates1[rid],
    ensures
        LogRangeMatchesQueue(
            queue,
            log,
            queueIndex,
            logIndexLower,
            logIndexUpper,
            nodeId,
            updates2,
        ),
    decreases logIndexUpper - logIndexLower,
{
    if logIndexLower == logIndexUpper {
        assert(queueIndex == queue.len());
        godel_subgoal_4(queue, log, queueIndex, logIndexLower, nodeId, updates2);
    } else {
        assert(logIndexLower < logIndexUpper);
        assert(log.contains_key(logIndexLower));

        if log.index(logIndexLower).node_id == nodeId {
            godel_subgoal_5(
                queue,
                log,
                queueIndex,
                logIndexLower,
                logIndexUpper,
                nodeId,
                updates1,
            );
            godel_subgoal_7(
                queue,
                log,
                queueIndex,
                logIndexLower,
                logIndexUpper,
                nodeId,
                updates1,
                updates2,
            );
            godel_subgoal_1(
                updates1,
                updates2,
                logIndexLower,
                logIndexUpper,
                logIndexLower + 1,
                logIndexUpper,
            );
            godel_subgoal_9(
                queue,
                log,
                queueIndex + 1,
                logIndexLower + 1,
                logIndexUpper,
                nodeId,
                updates1,
                updates2,
            );
            godel_subgoal_2(
                queue,
                log,
                queueIndex,
                logIndexLower,
                logIndexUpper,
                nodeId,
                updates2,
            );
        } else {
            godel_subgoal_6(
                queue,
                log,
                queueIndex,
                logIndexLower,
                logIndexUpper,
                nodeId,
                updates1,
            );
            godel_subgoal_1(
                updates1,
                updates2,
                logIndexLower,
                logIndexUpper,
                logIndexLower + 1,
                logIndexUpper,
            );
            godel_subgoal_9(
                queue,
                log,
                queueIndex,
                logIndexLower + 1,
                logIndexUpper,
                nodeId,
                updates1,
                updates2,
            );
            godel_subgoal_3(
                queue,
                log,
                queueIndex,
                logIndexLower,
                logIndexUpper,
                nodeId,
                updates2,
            );
        }
    }
}

proof fn LogRangeMatchesQueue_update_change<DT: Dispatch>(
    queue: Seq<nat>,
    log: Map<nat, LogEntry<DT>>,
    queueIndex: nat,
    logIndexLower: nat,
    logIndexUpper: nat,
    nodeId: nat,
    updates1: Map<ReqId, UpdateState<DT>>,
    updates2: Map<ReqId, UpdateState<DT>>,
)
    requires
        0 <= queueIndex <= queue.len(),
        logIndexLower <= logIndexUpper,
        LogRangeMatchesQueue(
            queue,
            log,
            queueIndex,
            logIndexLower,
            logIndexUpper,
            nodeId,
            updates1,
        ),
        forall|rid| #[trigger]
            updates1.contains_key(rid) ==> updates1[rid] is Placed && logIndexLower
                <= updates1[rid].arrow_Placed_idx() < logIndexUpper ==> updates2.contains_key(rid)
                && updates2[rid] === updates1[rid],
    ensures
        LogRangeMatchesQueue(
            queue,
            log,
            queueIndex,
            logIndexLower,
            logIndexUpper,
            nodeId,
            updates2,
        ),
{
}

}
