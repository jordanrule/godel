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

/// the log contains no entries with the given node id between the supplied indices
pub open spec fn LogRangeNoNodeId<DT: Dispatch>(
    log: Map<LogIdx, LogEntry<DT>>,
    start: LogIdx,
    end: LogIdx,
    node_id: NodeId,
) -> bool {
    decreases_when(start <= end);
    decreases(end - start);
    (start < end ==> {
        &&& log.contains_key(start)
        &&& log.index(start).node_id != node_id
        &&& LogRangeNoNodeId(log, start + 1, end, node_id)
    })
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
    log: Map<LogIdx, LogEntry<DT>>,
    a: nat,
    b: nat,
    node_id: NodeId,
)
    requires
        a < b,
        LogRangeNoNodeId(log, a, b, node_id),
    ensures
        log.contains_key(a),
        log.index(a).node_id != node_id,
        LogRangeNoNodeId(log, a + 1, b, node_id),
{
    assert(a <= b);
    assert(LogRangeNoNodeId(log, a, b, node_id));
    assert(a < b ==> {
        &&& log.contains_key(a)
        &&& log.index(a).node_id != node_id
        &&& LogRangeNoNodeId(log, a + 1, b, node_id)
    });
    assert(log.contains_key(a));
    assert(log.index(a).node_id != node_id);
    assert(LogRangeNoNodeId(log, a + 1, b, node_id));
}

proof fn godel_subgoal_1<DT: Dispatch>(
    queue: Seq<ReqId>,
    log: Map<LogIdx, LogEntry<DT>>,
    queueIndex: nat,
    a: nat,
    c: nat,
    node_id: NodeId,
    updates: Map<ReqId, UpdateState<DT>>,
)
    requires
        a < c,
        0 <= queueIndex <= queue.len(),
        log.contains_key(a),
        log.index(a).node_id != node_id,
        LogRangeMatchesQueue(queue, log, queueIndex, a + 1, c, node_id, updates),
    ensures
        LogRangeMatchesQueue(queue, log, queueIndex, a, c, node_id, updates),
{
    assert(a <= c);
    assert(LogRangeMatchesQueue(queue, log, queueIndex, a + 1, c, node_id, updates));
    assert(a < c ==> {
        &&& log.contains_key(a)
        &&& (log.index(a).node_id == node_id ==> {
            &&& queueIndex < queue.len()
            &&& updates.contains_key(queue.index(queueIndex as int))
            &&& updates.index(queue.index(queueIndex as int)) is Placed
            &&& updates.index(queue.index(queueIndex as int)).arrow_Placed_idx() == a
            &&& LogRangeMatchesQueue(
                queue,
                log,
                queueIndex + 1,
                a + 1,
                c,
                node_id,
                updates,
            )
        })
        &&& (log.index(a).node_id != node_id ==> LogRangeMatchesQueue(
            queue,
            log,
            queueIndex,
            a + 1,
            c,
            node_id,
            updates,
        ))
    });
    assert(LogRangeMatchesQueue(queue, log, queueIndex, a, c, node_id, updates));
}

proof fn godel_subgoal_2<DT: Dispatch>(
    queue: Seq<ReqId>,
    log: Map<LogIdx, LogEntry<DT>>,
    queueIndex: nat,
    a: nat,
    b: nat,
    c: nat,
    node_id: NodeId,
    updates: Map<ReqId, UpdateState<DT>>,
)
    requires
        a <= b <= c,
        0 <= queueIndex <= queue.len(),
        LogRangeNoNodeId(log, a, b, node_id),
        LogRangeMatchesQueue(queue, log, queueIndex, b, c, node_id, updates),
    ensures
        LogRangeMatchesQueue(queue, log, queueIndex, a, c, node_id, updates),
    decreases b - a,
{
    if a == b {
        assert(LogRangeMatchesQueue(queue, log, queueIndex, a, c, node_id, updates));
    } else {
        assert(a < b);
        godel_subgoal_0(log, a, b, node_id);
        assert(log.contains_key(a));
        assert(log.index(a).node_id != node_id);
        assert(LogRangeNoNodeId(log, a + 1, b, node_id));
        godel_subgoal_2(queue, log, queueIndex, a + 1, b, c, node_id, updates);
        assert(LogRangeMatchesQueue(
            queue,
            log,
            queueIndex,
            a + 1,
            c,
            node_id,
            updates,
        ));
        godel_subgoal_1(queue, log, queueIndex, a, c, node_id, updates);
    }
}

proof fn lemma_concat_LogRangeNoNodeId_LogRangeMatchesQueue_ind<DT: Dispatch>(
    queue: Seq<ReqId>,
    log: Map<LogIdx, LogEntry<DT>>,
    queueIndex: nat,
    a: nat,
    b: nat,
    c: nat,
    nodeId: nat,
    updates: Map<ReqId, UpdateState<DT>>,
)
    requires
        a <= b <= c,
        0 <= queueIndex <= queue.len(),
        LogRangeNoNodeId(log, a, b, nodeId),
        LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates),
    ensures
        LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates),
    decreases b - a,
{
    if a == b {
        assert(a == b);
        assert(LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates));
    } else {
        assert(a < b);
        godel_subgoal_0(log, a, b, nodeId);
        assert(log.contains_key(a));
        assert(log.index(a).node_id != nodeId);
        assert(LogRangeNoNodeId(log, a + 1, b, nodeId));
        lemma_concat_LogRangeNoNodeId_LogRangeMatchesQueue_ind(
            queue,
            log,
            queueIndex,
            a + 1,
            b,
            c,
            nodeId,
            updates,
        );
        assert(LogRangeMatchesQueue(
            queue,
            log,
            queueIndex,
            a + 1,
            c,
            nodeId,
            updates,
        ));
        assert(a < c);
        godel_subgoal_1(queue, log, queueIndex, a, c, nodeId, updates);
    }
}

proof fn concat_LogRangeNoNodeId_LogRangeMatchesQueue<DT: Dispatch>(
    queue: Seq<ReqId>,
    log: Map<LogIdx, LogEntry<DT>>,
    queueIndex: nat,
    a: nat,
    b: nat,
    c: nat,
    nodeId: nat,
    updates: Map<ReqId, UpdateState<DT>>,
)
    requires
        a <= b <= c,
        0 <= queueIndex <= queue.len(),
        LogRangeNoNodeId(log, a, b, nodeId),
        LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates),
    ensures
        LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates),
{
    lemma_concat_LogRangeNoNodeId_LogRangeMatchesQueue_ind(
        queue,
        log,
        queueIndex,
        a,
        b,
        c,
        nodeId,
        updates,
    );
}
}
