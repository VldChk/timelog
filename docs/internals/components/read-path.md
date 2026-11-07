# Internals: Read Path

Sources:
- `core/src/query/*`
- `core/src/query/tl_snapshot.c`

## Snapshot Acquisition (Current)

`Contract`
- Readers get a stable snapshot view for iterator lifetime.

`Implementation note`
- Snapshot capture uses writer lock + manifest acquire + memview capture/cache by epoch.
- The memview capture shares the memtable's in-order run and tombstones (refcounted buffers, F-043), copies the
  OOO head and pins the OOO runs and the sealed memruns: O(1) + O(OOO head) + O(sealed queue) under the writer lock.
- Snapshot acquire does not run a standalone seqlock retry loop in current implementation.
- Seqlock remains part of publication consistency boundaries.

## Query Planning and Execution

1. Build source set from L1, L0, and memview.
2. Prune by range using segment/page metadata.
3. Build iterators per source. All of L1 is one source: it starts at the first segment that reaches `t1` and
   opens the next segment when it reaches the end of one (F-089).
4. K-way merge by timestamp.
5. Apply tombstone visibility filtering. The deletes over the range come from two binary searches per source. When
   one source holds them all, the filter reads that source's array in place for the snapshot's lifetime; otherwise
   their union is built (F-102). A run of deleted records is passed with one seek when the delete is newer than every
   source but L1; over L1 the seek checks only the segments it would pass, and only when some L1 segment is as new as
   the delete (F-233).

## Point vs Range

- Range iterators implement `[t1, t2)` semantics.
- Point lookup path is optimized but equivalent to exact timestamp semantics. It holds at most 256 matches; past
  that it frees them and streams every match through the range path, `tl_iter_equal` (F-049).

`Contract`
- API guarantee is non-decreasing timestamp output with duplicates preserved.
- Tie-order stability is not a public guarantee.
