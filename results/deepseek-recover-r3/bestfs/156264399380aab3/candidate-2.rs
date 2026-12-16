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

proof fn lemma_LogRangeNoNodeId_contains_entries_up_to_here<DT: Dispatch>(
    log: Map<LogIdx, LogEntry<DT>>,
    a: nat,
    b: nat,
    nodeId: nat,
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
        lemma_LogRangeNoNodeId_contains_entries_up_to_here(log, a + 1, b, nodeId);
        assert forall|i: nat| 0 <= i < b implies log.contains_key(i) by {
            if i == a {
                assert(log.contains_key(a));
            } else {
                assert(0 <= i < b);
                assert(i >= a + 1);
            }
        }
    }
}

proof fn lemma_LogRangeMatchesQueue_contains_entries_up_to_here<DT: Dispatch>(
    queue: Seq<ReqId>,
    log: Map<LogIdx, LogEntry<DT>>,
    queueIndex: nat,
    b: nat,
    c: nat,
    nodeId: nat,
    updates: Map<ReqId, UpdateState<DT>>,
)
    requires
        0 <= queueIndex <= queue.len(),
        b <= c,
        LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates),
    ensures
        LogContainsEntriesUpToHere(log, c),
    decreases c - b,
{
    if b < c {
        assert(log.contains_key(b));
        if log.index(b).node_id == nodeId {
            assert(LogRangeMatchesQueue(queue, log, queueIndex + 1, b + 1, c, nodeId, updates));
            lemma_LogRangeMatchesQueue_contains_entries_up_to_here(
                queue, log, queueIndex + 1, b + 1, c, nodeId, updates,
            );
        } else {
            assert(LogRangeMatchesQueue(queue, log, queueIndex, b + 1, c, nodeId, updates));
            lemma_LogRangeMatchesQueue_contains_entries_up_to_here(
                queue, log, queueIndex, b + 1, c, nodeId, updates,
            );
        }
        assert forall|i: nat| 0 <= i < c implies log.contains_key(i) by {
            if i == b {
                assert(log.contains_key(b));
            } else {
                assert(i >= b + 1);
            }
        }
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
    lemma_LogRangeNoNodeId_contains_entries_up_to_here(log, a, b, nodeId);
    lemma_LogRangeMatchesQueue_contains_entries_up_to_here(
        queue, log, queueIndex, b, c, nodeId, updates,
    );
    if a == b {
        assert(LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates));
    } else {
        assert(a < b);
        assert(log.contains_key(a));
        assert(log.index(a).node_id != nodeId);
        assert(LogRangeNoNodeId(log, a + 1, b, nodeId));
        assert(LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates));
        concat_LogRangeNoNodeId_LogRangeMatchesQueue(
            queue, log, queueIndex, a + 1, b, c, nodeId, updates,
        );
        assert(LogRangeMatchesQueue(queue, log, queueIndex, a + 1, c, nodeId, updates));
        assert(LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates));
    }
}
}
