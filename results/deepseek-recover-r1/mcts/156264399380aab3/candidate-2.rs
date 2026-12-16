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
    // Prove the recommendation: log contains all entries up to c.
    assert forall|i: nat| 0 <= i < c ==> log.contains_key(i) by {
        if i < b {
            // Induction over LogRangeNoNodeId(log, a, b, nodeId) to show log.contains_key(i).
            proof fn lemma_no_node_id_contains<DT: Dispatch>(
                log: Map<LogIdx, LogEntry<DT>>,
                start: nat,
                end: nat,
                node_id: nat,
                i: nat,
            )
                requires
                    start <= end,
                    LogRangeNoNodeId(log, start, end, node_id),
                    start <= i < end,
                ensures
                    log.contains_key(i),
                decreases end - start,
            {
                if start < end {
                    assert(log.contains_key(start));
                    if i == start {
                    } else {
                        lemma_no_node_id_contains(log, start + 1, end, node_id, i);
                    }
                }
            }
            lemma_no_node_id_contains(log, a, b, nodeId, i);
        } else {
            // Induction over LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates)
            // to show log.contains_key(i).
            proof fn lemma_matches_queue_contains<DT: Dispatch>(
                queue: Seq<ReqId>,
                log: Map<LogIdx, LogEntry<DT>>,
                queueIndex: nat,
                lower: nat,
                upper: nat,
                nodeId: nat,
                updates: Map<ReqId, UpdateState<DT>>,
                i: nat,
            )
                requires
                    lower <= upper,
                    0 <= queueIndex <= queue.len(),
                    LogRangeMatchesQueue(queue, log, queueIndex, lower, upper, nodeId, updates),
                    lower <= i < upper,
                ensures
                    log.contains_key(i),
                decreases upper - lower,
            {
                if lower < upper {
                    assert(log.contains_key(lower));
                    if i == lower {
                    } else {
                        if log.index(lower).node_id == nodeId {
                            lemma_matches_queue_contains(
                                queue, log, queueIndex + 1, lower + 1, upper, nodeId, updates, i,
                            );
                        } else {
                            lemma_matches_queue_contains(
                                queue, log, queueIndex, lower + 1, upper, nodeId, updates, i,
                            );
                        }
                    }
                }
            }
            lemma_matches_queue_contains(queue, log, queueIndex, b, c, nodeId, updates, i);
        }
    }

    // Prove LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates)
    // by recursion on b - a.
    proof fn lemma_concat<DT: Dispatch>(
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
            // LogRangeMatchesQueue(queue, log, queueIndex, a, c, ...) is exactly the
            // hypothesis since a == b.
        } else {
            // a < b, so LogRangeNoNodeId(log, a, b, nodeId) unfolds.
            assert(log.contains_key(a));
            assert(log.index(a).node_id != nodeId);
            // LogRangeNoNodeId(log, a + 1, b, nodeId) holds.
            assert(LogRangeNoNodeId(log, a + 1, b, nodeId));
            // Recursively establish LogRangeMatchesQueue(queue, log, queueIndex, a + 1, c, ...).
            lemma_concat(queue, log, queueIndex, a + 1, b, c, nodeId, updates);
            // Now unfold LogRangeMatchesQueue at a: since log.index(a).node_id != nodeId,
            // the remote case applies.
            assert(LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates));
        }
    }

    lemma_concat(queue, log, queueIndex, a, b, c, nodeId, updates);
}
}
