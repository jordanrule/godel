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

proof fn lemma_LogRangeNoNodeId_contains<DT: Dispatch>(
    log: Map<LogIdx, LogEntry<DT>>,
    a: nat,
    b: nat,
    nodeId: NodeId,
)
    requires
        a <= b,
        LogRangeNoNodeId(log, a, b, nodeId),
    ensures
        LogContainsEntriesUpToHere(log, b),
    decreases b - a,
{
    if a < b {
        assert(log.contains_key(a));
        assert(log.index(a).node_id != nodeId);
        lemma_LogRangeNoNodeId_contains(log, a + 1, b, nodeId);
        assert forall|i: nat| 0 <= i < b implies log.contains_key(i) by {
            if i < a + 1 {
                assert(i == a);
            } else {
                assert(0 <= i < b);
            }
        };
    } else {
        assert(a == b);
        assert forall|i: nat| 0 <= i < b implies log.contains_key(i) by {
            assert(i < a);
        };
    }
}

proof fn lemma_LogRangeMatchesQueue_contains<DT: Dispatch>(
    queue: Seq<ReqId>,
    log: Map<LogIdx, LogEntry<DT>>,
    queueIndex: nat,
    lo: LogIdx,
    hi: LogIdx,
    nodeId: NodeId,
    updates: Map<ReqId, UpdateState<DT>>,
)
    requires
        0 <= queueIndex <= queue.len(),
        lo <= hi,
        LogContainsEntriesUpToHere(log, lo),
        LogRangeMatchesQueue(queue, log, queueIndex, lo, hi, nodeId, updates),
    ensures
        LogContainsEntriesUpToHere(log, hi),
    decreases hi - lo,
{
    if lo < hi {
        assert(log.contains_key(lo));
        if log.index(lo).node_id == nodeId {
            assert(queueIndex < queue.len());
            assert(updates.contains_key(queue.index(queueIndex as int)));
            assert(updates.index(queue.index(queueIndex as int)) is Placed);
            assert(updates.index(queue.index(queueIndex as int)).arrow_Placed_idx() == lo);
            lemma_LogRangeMatchesQueue_contains(
                queue,
                log,
                queueIndex + 1,
                lo + 1,
                hi,
                nodeId,
                updates,
            );
        } else {
            lemma_LogRangeMatchesQueue_contains(
                queue,
                log,
                queueIndex,
                lo + 1,
                hi,
                nodeId,
                updates,
            );
        }
        assert forall|i: nat| 0 <= i < hi implies log.contains_key(i) by {
            if i < lo + 1 {
                assert(i == lo);
            } else {
                assert(0 <= i < hi);
            }
        };
    } else {
        assert(lo == hi);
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
    if a < b {
        assert(log.contains_key(a));
        assert(log.index(a).node_id != nodeId);
        assert(LogRangeNoNodeId(log, a + 1, b, nodeId));
        concat_LogRangeNoNodeId_LogRangeMatchesQueue(
            queue,
            log,
            queueIndex,
            a + 1,
            b,
            c,
            nodeId,
            updates,
        );
        assert(LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates));
    } else {
        assert(a == b);
        assert(LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates));
    }
    lemma_LogRangeNoNodeId_contains(log, a, b, nodeId);
    assert(LogContainsEntriesUpToHere(log, b));
    lemma_LogRangeMatchesQueue_contains(queue, log, queueIndex, b, c, nodeId, updates);
    assert(LogContainsEntriesUpToHere(log, c));
    assert(LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates));
}
}
