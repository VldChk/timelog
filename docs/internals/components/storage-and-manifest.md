# Internals: Storage and Manifest

Sources:
- `core/src/storage/tl_page.*`
- `core/src/storage/tl_segment.*`
- `core/src/storage/tl_manifest.*`
- `core/src/storage/tl_window.*`

## Immutable Layout

- Pages store sorted timestamp and handle columns.
- Segments group pages and metadata bounds.
- Pages are refcounted: a segment holds one reference per catalog page, an L1 segment can share pages with the
  segment it replaced (F-103), and a page is freed with the last segment that holds it.
- Manifest is immutable and copy-on-write published.

## Level Semantics

`Contract`
- L0 overlap is allowed.
- L1 is non-overlapping by window constraints.

## Publication

`Implementation note`
- New manifests are built off-lock, then swapped atomically in short publish sections.
- Old manifests remain valid for pinned snapshots until refcount release.

## Metadata Integrity

- min/max bounds and page catalogs are used for pruning.
- Window mapping enforces L1 partition invariants.
