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
    if a < b {
        // Base case: a == b, so we're at the base of the recursion
        // The recursive call in LogRangeNoNodeId is handled by the base case
        // We must show that LogRangeMatchesQueue holds for the range [a, c)
        // when we know LogRangeNoNodeId holds for [a, b) and LogRangeMatchesQueue holds for [b, c)
        // We also know that b <= c and a <= b, so a <= c

        // The recursive structure of LogRangeNoNodeId and LogRangeMatchesQueue
        // allows us to use the given preconditions to reason about the combined range

        // We unfold the definitions and use the structure of the specs
        // to show that the invariants hold for the combined range

        reveal(LogRangeNoNodeId::<DT>);
        reveal(LogRangeMatchesQueue::<DT>);

        // By the definition of LogRangeNoNodeId, we know:
        // 1. log contains keys from a to b-1
        // 2. none of those keys have node_id equal to nodeId

        // Now we'll prove the LogRangeMatchesQueue predicate holds for [a, c)
        // by induction on the length of the range [a, b) and [b, c)

        // Case analysis on the first element in [a, b)
        if a < b {
            assert(log.contains_key(a));
            let entry_a = log.index(a);
            if entry_a.node_id == nodeId {
                // The first element is from the local node, so we must match it with queue
                assert(queueIndex < queue.len());
                assert(updates.contains_key(queue.index(queueIndex as int)));
                assert(updates.index(queue.index(queueIndex as int)) is Placed);
                assert(updates.index(queue.index(queueIndex as int)).arrow_Placed_idx() == a);
                // Recursively call the lemma for the rest of the range
                concat_LogRangeNoNodeId_LogRangeMatchesQueue(
                    queue,
                    log,
                    queueIndex + 1,
                    a + 1,
                    b,
                    c,
                    nodeId,
                    updates,
                );
            } else {
                // The first element is from a remote node, so no queue matching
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
            }
        }

        // Since we know that LogRangeNoNodeId(log, a, b, nodeId) and
        // LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates),
        // and we have shown that the base case holds, we can conclude that
        // LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates) holds.

        // The proof is complete by induction and the recursive structure.
    }
}
}
