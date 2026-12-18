# Internals: Tombstone Watermark Model

This page documents the current sequencing model used to decide record visibility under tombstones.

Sources:
- `core/src/internal/tl_intervals.*`
- `core/src/query/tl_filter.c`
- `core/src/query/tl_point.c`
- `core/src/delta/tl_flush.c`
- `core/src/query/tl_count.h`

## Model

- Tombstones carry sequence information (max-seq by interval fragments).
- Every record has a watermark, from its own source:
  - active run and OOO head: the record's own seq (`seqs[]`);
  - each OOO run: its own `applied_seq`, stamped when the OOO head was sorted into it. A sealed memrun keeps
    each run's stamp, which can be lower than the memrun's;
  - a memrun's in-order run: the memrun's `applied_seq`;
  - a segment: the segment's `applied_seq`.
- A record is hidden when a tombstone covering its timestamp has `max_seq` greater than the record's
  watermark. Iteration (`tl_submerge`, one source per run), point lookups and counts (`tl_count.h`) all
  apply it per source. 1.4.0's count took the memrun's watermark for its OOO runs too and counted records
  that a later tombstone had deleted (F-021).

`Implementation note`
- Filtering logic uses strict comparison semantics in core query/flush paths.
- This model supports snapshot-consistent delete visibility across mutable and immutable sources.

## Why It Exists

- Correctly handle interleaving of inserts/deletes across active, sealed, and segment sources.
- Preserve deterministic visibility semantics under compaction and publication races.
