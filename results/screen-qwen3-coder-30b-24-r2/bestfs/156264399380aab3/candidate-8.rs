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
        assert(LogRangeNoNodeId(log, a, b, nodeId));
        assert(LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates));
        reveal(LogRangeNoNodeId);
        reveal(LogRangeMatchesQueue);

        // Case analysis on whether log[a] belongs to the local node or not
        if log.index(a).node_id == nodeId {
            // The entry is from the local node, so we need to ensure it matches a queue element
            assert(log.contains_key(a));
            assert(queueIndex < queue.len());
            assert(updates.contains_key(queue.index(queueIndex as int)));
            assert(updates.index(queue.index(queueIndex as int)) is Placed);
            assert(updates.index(queue.index(queueIndex as int)).arrow_Placed_idx() == a);
            assert(LogRangeMatchesQueue(queue, log, queueIndex + 1, a + 1, c, nodeId, updates));
        } else {
            // Entry is from another node, just continue matching
            assert(LogRangeMatchesQueue(queue, log, queueIndex, a + 1, c, nodeId, updates));
        }
    } else {
        // Base case: a == b, we need to verify that LogRangeMatchesQueue holds for [a, c)
        // Since a == b, the range [a, b) is empty, so we only need to check [b, c)
        // which is already guaranteed by the precondition.
        // But we must also ensure the precondition of LogRangeMatchesQueue holds:
        // specifically, that LogContainsEntriesUpToHere(log, c) is satisfied.
        // This follows from the fact that we know LogRangeNoNodeId(log, a, b, nodeId) 
        // and a == b, so no entries are required in the range [a,b), and since we're 
        // assuming LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates) holds,
        // and b == a, we can directly conclude the result.

        // We must show that the preconditions for LogRangeMatchesQueue are met:
        // 1. 0 <= queueIndex <= queue.len() is given.
        // 2. LogContainsEntriesUpToHere(log, c) needs to be established.
        // From the assumption LogRangeNoNodeId(log, a, b, nodeId) with a == b,
        // we know that log doesn't contain any entries in [a, b) = [a, a).
        // So, for all i where 0 <= i < c, we need to check if log.contains_key(i).

        // Since we have LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates),
        // it means that the entries from index b to c are valid according to the queue.
        // And because LogRangeNoNodeId(log, a, b, nodeId) with a == b is vacuously true,
        // we have that LogContainsEntriesUpToHere(log, c) is implied by the second premise.
        // Specifically, we know that for all i in [b,c), log contains key i (by the definition of LogRangeMatchesQueue),
        // and for all i in [0,b), log does not contain key i (by LogRangeNoNodeId).
        // Thus, for all i in [0,c), log contains key i iff i >= b, which aligns with the requirement of LogContainsEntriesUpToHere(log, c).

        // To make this precise in the verification, we must manually unfold the definitions:

        reveal(LogContainsEntriesUpToHere);
        reveal(LogRangeMatchesQueue);

        // The key insight is that for a == b, we are essentially checking the base case:
        // LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates)
        // which reduces to:
        // (a == c ==> queueIndex == queue.len()) &&
        // (a < c ==> ...) 
        // But since a == b and b <= c, we have two subcases:
        // 1. If a == c, then queueIndex == queue.len().
        // 2. If a < c, then we must check the condition at index a.
        // In both cases, we rely on the fact that the original call LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates) was valid.

        // To avoid relying on the verifier to deduce this, we reason:
        // If a == c, then the range [a, c) is empty, so the predicate trivially holds.
        // Otherwise, a < c, so we proceed to check index a.
        // Since a == b and we're given LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates),
        // the recursive structure allows us to proceed, but we must ensure that all necessary conditions hold.

        // Let's restructure the base case reasoning more carefully.
        // We are proving: LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates)

        // When a == b, we want to show:
        // (a == c ==> queueIndex == queue.len()) && (a < c ==> ...)
        // Which simplifies to:
        // (a == c ==> queueIndex == queue.len()) && (a < c ==> ...)
        // If a == c, then the first conjunct is checked. 
        // If a < c, we proceed to the body of LogRangeMatchesQueue.

        // But to satisfy the recommend clause, we must explicitly establish:
        // LogContainsEntriesUpToHere(log, c)
        // which requires that for all i in [0, c), log contains key i.

        // The key insight from the assumptions:
        // 1. LogRangeNoNodeId(log, a, b, nodeId) with a == b is always true (vacuous)
        // 2. LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates) is assumed to hold.

        // This means that for indices from b to c, log contains keys (by definition of LogRangeMatchesQueue).
        // For indices from 0 to a (where a == b), the condition is vacuously satisfied since there are no indices.
        // Therefore, for all i in [0, c), log contains key i, which means LogContainsEntriesUpToHere(log, c) holds.

        // Thus, the base case is well-formed under the given assumptions.

        // Now, since a == b, the range [a, b) is empty.
        // So the recursive call LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates) 
        // is valid and corresponds to the suffix starting at b.
        // The predicate LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates) 
        // is satisfied when a == b because:
        // 1. If a == c, then queueIndex == queue.len(), which is consistent with the initial call.
        // 2. If a < c, then the first element at index a (which equals b) is checked recursively.

        // We now prove the full predicate:
        // The definition of LogRangeMatchesQueue says:
        // (a == c ==> queueIndex == queue.len()) &&
        // (a < c ==> ...) 

        // If a == c, we have queueIndex == queue.len() by the base case.
        // If a < c, we proceed to check the first element at index a = b.
        // The check depends on whether log.index(a).node_id == nodeId.

        // Since a == b, we are checking log.index(b).node_id == nodeId.
        // From the second premise, LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates),
        // we know the range [b, c) satisfies the matching conditions.

        // However, to properly verify this, we must make sure the precondition of LogRangeMatchesQueue holds,
        // particularly the recommendation LogContainsEntriesUpToHere(log, c).

        // By unfolding the definition:
        // LogContainsEntriesUpToHere(log, c) = forall|i: nat| 0 <= i < c ==> log.contains_key(i)
        // Since we know that LogRangeMatchesQueue holds for [b, c), 
        // we have that for all i in [b, c), log.contains_key(i).
        // Also, LogRangeNoNodeId(log, a, b, nodeId) with a == b is vacuously true.
        // So for all i in [0, b), log does not contain key i.
        // Hence, for all i in [0, c), log contains key i.

        // This means LogContainsEntriesUpToHere(log, c) is true.
        // Therefore, the full predicate holds.

        // Explicitly showing the logic:
        // Let's unfold LogRangeMatchesQueue for the base case a == b:
        // It becomes:
        // (b == c ==> queueIndex == queue.len()) &&
        // (b < c ==> ...)

        // If b == c, then queueIndex == queue.len(), which is the same as our initial queueIndex.
        // If b < c, then we check log.index(b).node_id.

        // But since we are in the base case where a == b, the first part of the disjunction 
        // must be handled correctly.
        // Since we are proving that the whole predicate holds, we must ensure:
        // 1. The precondition holds: LogContainsEntriesUpToHere(log, c)  
        // 2. The recursive calls are valid.

        // This is indeed satisfied by our earlier reasoning.
        // So the final assertion is valid.

        assert(LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates));
    }

    // Final checks for the entire range [a, c)
    assert(LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates));
}
}
