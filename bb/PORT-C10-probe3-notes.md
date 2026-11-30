# Notes on a free run past move 2,768,972 (`c10-probe3`)

These notes are a session's account of one exploratory run, its
measurements, and what it seems to say about where the bound grows
next. They may be wrong in places. The measurements are single runs on
a shared 4-core, 15 GB container, often beside other work, and the
estimates rest on them and on the busycoq-L3 and bb6-notes logs, which
this session has read but not rechecked.

## The harness

- A `Program` harness outside the repository, after the one of
  `bb/PORT-C10-ctok-notes.md`, over the load list of
  `bb/l3c10bound-615501.sh` without its data and goal files, reads a
  text checkpoint and picks each move by trying a list of indices in
  order. The indices are those of `s15-lm`, and index 200 is
  `c10-move-h` (`bb/l3c10-ctrain.sl`), the move of `c10-run6`, which
  the goals' pieces 0 to 21 run. Move numbers count as in
  `bb/PORT-C10-ctok-notes.md` (the harness's count plus 10,597).
- Its own costs, none of them in the repository's code: counting the
  right runs on every move took about 4 ms a move at 2.1 million runs
  (now done every 8,192 moves), and printing a checkpoint as one rope
  peaked at about 400 bytes a run (now written 65,536 runs at a time,
  with the same text). Reading a text checkpoint back seems
  superlinear: about 19 s at 9 MB and about 380 s at 46 MB.

## The epoch-4 counter

- From move 2,768,972 the right side holds, in front of the
  2,044,653-bit gap, words of 15,697 runs, each with one gap of
  `7870 + 4k` bits, `k = 0, 1, ...`. This seems to be lin3s12's
  level-5 counter (bb6-notes STATUS.md), whose 1,959 A-ends each add
  one such word, so the number of words seems to count its cycles.
- With the probe's `s15-lm` order the run made 2 words in about 2.07
  million moves (`k = 0` by move 2,768,972, `k = 1` by move 2,841,643).
  `s15-lm` has no AEND (`c-aend-v`), TRAIN (`try-trainl`,
  `try-traingl`) or big jump (`try-bigj`, `try-bigjc`); that seems to
  be why.
- With index 200 alone the run makes about 120 words every 250,000
  moves, about 2,100 moves a word:

| move | words | right runs |
|---|---|---|
| 2,841,643 | 2 | 2,116,587 |
| 3,091,643 | 121 | 3,986,046 |
| 3,841,643 | 479 | 9,617,493 |
| 4,091,643 | 599 | 11,494,572 |
| 4,591,643 | 838 | 15,248,844 |
| 4,841,643 | 958 | 17,125,850 |

- The cost grows with the right side: about 4 ms a move at 3 million
  right runs and about 7 ms at 15 million (5,951 s user for the million
  moves to 4,841,643, peak RSS 2.7 GB, a checkpoint print included).
  In stack samples the time is spread over the GC, big-number
  arithmetic, and `rns-same` (the equality `c-certify` ends on).
- If the 1,959 cycles hold, about 1,000 words remain at move 4,841,643,
  about 2.1 million moves, and the right side would end the counter
  with about 33 million runs.

## The ABSORB fold's scan (`rg-fold`)

- With the `s15-lm` order at move 2,841,643 every move took about
  2.3 s, all of it in index 41 (`mac-absorbf`): `rg-fold` walked the
  whole right side (2.1 million runs, recursing once per run) looking
  for a chain of markers to fold, found none, and the move went to M9.
  Each other index tried alone took well under a second there.
- `rg-fold` now looks at the first 4,096 items of the right side only;
  past that `mac-absorbf` is `mac-absorb3`, as it is when no chain is
  found. From move 2,841,643 the `s15-lm` order then ran 2,000 moves
  in about 3 s.
- With it, `bb/l3c10bound.sl` PASS (82 s user, 0.83 GB) and
  `OMP_NUM_THREADS=2 bb/l3c10bound-615501.sh` PASS (25:52 wall,
  2,971 s user, 3.45 GB, beside the probe run). The goals compare each
  piece's end with its checkpoint, so the bound has not changed their
  configurations; whether some fold now falls to `mac-absorb3` there
  has not been checked beyond the total time.

## The span

| move | log10 of the span |
|---|---|
| 2,768,972 | about 615,501.88 |
| 2,841,643 | about 615,501.88 |
| 4,841,643 | about 615,501.88 |

Computed as in `bb/PORT-C10-ctok-notes.md`, outside the repository.

## Where the span seems to grow next

From bb6-notes STATUS.md (lin3s12, lin3s17, lin3s20, lin3e45), not
checked here:

- After the counter, the stack phase of the next epoch starts with a
  walk of about 30.6 million runs, FDESC, VDESC2 at the frontier gap
  and RESUME1 at level 15,697, and then about 977 climbers.
- No object larger than the 2,044,654-bit frontier object seems to
  appear before climber 123, where the climber's register (model size
  3,932,523) reaches the frontier object and the result is a frozen
  object of 5,977,180. If the span then follows the largest object as
  it has so far (2q + 3 bits for a register at level q), it would grow
  to about 10^1,183,800 and then to about 10^1,799,300 there.
- lin3s17 and lin3s20 list the walls they met on the way: the A_3 CHILD
  (FO251177, 5.9 GB in Rocq's extracted engine), the A_4 CHILD (about a
  million levels), the B_3 overflow at about 502,000 digits, JUNC at
  3 million digits, and VDESC2's cost, quadratic in the level.
