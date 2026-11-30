# Notes on the goals past the 10^110012 endpoint (`bb/l3c10bound-261160.sl`, `bb/l3c10bound-615501.sl`)

These notes are a session's account of the code on this branch and of
its measurements. They may be wrong in places; the measurements are
single runs on a shared 4-core, 15 GB container unless stated.

## The span over token runs and marker trains (`bb/rle.sl`)

- `rtrim` takes any list and returns a `TmR`: `TmOk` with the trimmed
  list, its `Eqz` and `Trim`, or `TmNo`. An item before a part that ends
  in a one is kept whatever it is (`hd-eqz`, `hd-last`). In the blank
  tail, a marker train of `M >= 1` markers ends in a one (`trg-last`), and
  a train or token run with no blocks is dropped; a token run with
  blocks there is refused (`TmNo`), so the span checks fail on it. No
  probe configuration seen here has one there.
- `rsum` takes any item (`hd-len`): a marker train `MkRg p M` is summed
  marker by marker, `g_q + 6` each with `g_q + 2 = 2^(2q+3)` from one
  `shl` (`trg-len`, `rg-gap`), and a token run block by block from its
  recurrence `v_(i+1) = a v_i + c`, `|pre| + v_i + |post|` each
  (`trn-len`, `rt-blk-len`), with `rsum` on `pre` and `post`. Neither is
  a closed form: at move 368,972 below, the train `MkRg 433776 433775`
  costs one `shl` and one addition of numbers of up to about 870,000
  bits per marker (a few seconds in a scratch OCaml loop).
- `span-all` and `span-check` call these without the old flatness
  check (`flat-dec` and `Fln` are gone).

## The checkpoint format (`bb/l3c10-bstr.sl`)

- A side (`BSd s L r`) is a list of chunks, each a tag byte: 0 ends the
  list, 1 is a flat chunk (a bit and a `PGen` in the bytes of `BP`,
  expanded by `PEv` and `AltEv` and appended with `Cat`), 2 a marker
  train (`p`, `M` as `BNum`s), 3 a token run (`fwd`, then `k v a c` as
  `BNs`, then `pre` as a side, `b`, `post` as a side). `GenC s e` is the
  configuration: `q`, `h`, the left side and the right side.
- `bsd-fn` and `genc-fn` give functionality; `gen-c` decodes;
  `rc-to` decodes a target and compares it with `rq-eq`. `RchC`,
  `ReachC`, `SpanC`, `rchc-cat`, `rc-run` and `rc-span` are the old
  format's chain over it, and `ReachBC`, `rchbc-cat` and `rbc-run` join
  an old-format checkpoint to a new one.
- `bb/l3c10-bstr-gen.py`: `crd` reads a probe's text checkpoint
  (`show-cfg`), `cenc` encodes it (flat chunks fitted with the old
  `fastfit`) and checks it against `cdec`, `--cdata` writes a data file,
  and `--extend` writes a goal from the old goal's pieces 0 to 23, the
  index script and the new checkpoints.

## The goals

- The old goal's checkpoint literals are now `bb/l3c10-bstr-data/g110.sl`,
  which `bb/l3c10bound-110012-bstr.sh` loads before the goal file.
- The index script `bb/l3c10-bstr-data/script615.txt` is the index each
  probe move took, moves 1 to 768,972 from `q1618` (the old goal's
  `g24`; its first three are the old script's steps 1,619 to 1,621), read
  from the probe logs of the runs described in
  `bb/PORT-C10-probe-notes.md` and `bb/PORT-C10-ctok-notes.md`.
- Checkpoints (moves from `g24`), each `bb/l3c10-bstr-data/kM.sl`:
  3,890, 10,557, 20,187, 32,551, 49,995, 367,841 and 368,972, taken from
  scripted reruns of the probe harness.
- `bb/l3c10bound-261160.sl` (`bb/l3c10bound-261160.sh`): the old
  pieces 0 to 23, then pieces 24 to 29 over the checkpoints up to move
  367,841, and piece 30 runs to move 368,972 and checks the span
  against 10^261160. The goal is
  `(NoHaltBelow l3 (MkConf (Zero) (Nil (Bool)) (BFalse) (Nil (Bool))) N)`
  with `N` the literal 10^261160, discharged as the old goal is.
- `bb/l3c10bound-615501.sl` (`bb/l3c10bound-615501.sh`): the same, with
  piece 30 ending at the checkpoint of move 368,972 and piece 31 running
  from there to move 768,972 and checking the span against 10^615501.
- Pieces 26 and 28 hold the CHILD moves 10,558 and 32,552 at their
  starts. With the CHILD's reach of `bb/l3c10-ctrain.sl`
  (`bb/PORT-C10-mem-notes.md`) these take about 0.5 and 0.7 GB in
  scratch runs; the measurements below that put them at about 7 to
  7.5 GB were made with the explicit reach.

## Measurements

| run | result |
|---|---|
| `bb/l3c10bound.sl`, `--goal proved` | PASS, 88.2 s user, 0.83 GB |
| `bb/l3c10bound-110012-bstr.sh` under `/usr/bin/time -v`, alone, data in `g110.sl` | PASS, exit 0, 9:48 wall, 2,168 s user, 3.45 GB |
| `bb/l3c10bound-261160.sh` under `/usr/bin/time -v`, alone | PASS, exit 0, 21:19 wall, 3,801 s user, 7.70 GB peak (one piece); up to about 14.1 GB in use on the machine (samples every 10 s), so four workers seem near this machine's limit |

Single pieces run alone (each with the file list's elaboration, about
25 s): piece 24 282 s user, 2.9 GB; piece 28 393 s user, 7.3 GB;
piece 30 275 s user, 0.85 GB. In scratch runs, `rc-span` with no moves
took about 90 s user at move 768,972 (10^615501 accepted, 10^615502
refused) and about 55 s plus the run at move 368,972.

| run | result |
|---|---|
| `OMP_NUM_THREADS=3 bb/l3c10bound-615501.sh` under `/usr/bin/time -v`, alone | PASS, exit 0, 23:59 wall, 3,463 s user, 7.46 GB peak (one piece); up to about 13.9 GB in use on the machine |
| four workers, an earlier order (28, 24, 30, 31, 27, …) | piece 28 killed for lack of memory (about 7.45 GB); the run was stopped |

## For the Rocq side: CHILD, CHAIN and piece 31

Written for the busycoq-L3 workers, who read these notes. This session
has not matched its move numbers to Rocq's climber numbers, so which
move here is the level-3 CHILD at climber 79 (`childLRT 4`), or the
last CHAIN of the sweep before epoch 3's JUNC (`chainLoopSW`), is not
checked. What the goal does at its CHILD and CHAIN moves in general:

- CHILD (`bb/l3c10-ctrain.sl`, `reach-c`; details in
  `bb/PORT-C10-mem-notes.md`): the cascade is written as one token run
  (`c-fdesct q`, a forward `MkRt` with an affine recurrence and a closed
  form for its cell total) instead of explicit runs; the walk over it is
  `c-wr-c`, which leaves a marker train (`MkRg p M`, gaps
  `g_p + 2 = 2^(2p+3)`); the climb is `mac-chainx` (`cx-train`,
  `train-chk`, after lin3s16's `try_childTF_v` and the InvB/fastStep8
  register law) over that train. The moves are still simulated, only
  with the descent and walked markers kept compact. In scratch runs the
  two largest CHILD moves (10,558 and 32,552 here) went from about 7.4 GB
  to about 0.5 and 0.7 GB.
- CHAIN: index 46 (`mac-chainx`, the train CHAIN loop) is tried before
  index 40 (`mac-chain3g`). The fold of explicit markers into trains in
  front of CHAIN is not used (see `bb/PORT-C10-mem-notes.md`).
- Piece 31 (moves 368,972 to 768,972, ending at the configuration whose
  span is checked against 10^615501): about 92 s wall and 0.59 GB peak,
  run alone, three pieces at a time. In the free-running probe over the
  same moves the slowest move was `mac-chainx` at move 368,976 (58 s)
  and the peak RSS about 0.74 GB.

### Rocq's two blocked moves, located here

Matched by configuration (run counts, bit-lengths of the counter, the
`MkRg` item), not by move number, in scratch replays of the goal's
script (`bb/l3c10-bstr-data/script615.txt`, moves counted as there).
Single runs; the peaks include loading a text checkpoint, given in
parentheses. This session reads Rocq's "`1^(2^k)`" as a counter of
`k` bits, and Rocq's `TReg(433776, 433774)` as this side's
`MkRg 433776 433775` (an apparent difference of convention in `M`, not
checked).

- Climber 79's level-3 CHILD (Rocq move 1220499407) seems to be move
  15,144 here, index 42 (`reach-c`): afterwards the counter has 62,762
  bits, the left side 2,105,572 runs, the right side `0^3 1^12 0 1^12 …`
  for 75,214 runs and then the train as one `MkRg` item; the next move is
  index 137, which seems to be Rocq's PLACE(62760). The move took about
  1.6 s and 0.44 GB (0.32 GB). The train is not opened, and the cascade's
  token run and the climb's marker train exist only inside the move.
- The same CHILD at Rocq's climbers 95, 111, 143, 159 and 175 seems to be
  moves 20,170, 25,983, 40,843, 49,904 and 59,715 here: each about 1.0 to
  1.6 s, the train kept as one item, peaks dominated by the checkpoint
  (5.67 GB at 20,170 comes from 62,754 big runs present before the move).
  Climber 127 (FE125524) seems to be move 32,552: 11.4 s, 0.43 GB
  (0.23 GB), counter 125,524 to 251,050 bits.
- The last CHAIN of epoch 3's end sweep (Rocq move 1220502119) seems to be
  move 368,976 here, index 46 (`mac-chainx`): from a 502,102-bit counter,
  it crosses the whole `MkRg 433776 433775` train in one move, leaving
  about 1.59 million small explicit runs on the right and an 867,558-bit
  counter; 74 s, 0.41 GB (0.14 GB). Move 368,977 (M9) then gives Rocq's
  CHAIN state (left 18,274 runs, right 1,590,082); moves 368,978 to
  368,981 (M9 rounds at the frontier) seem to cover Rocq's CHAIN, PEEL and
  JUNC at a different granularity; move 368,982 (M9) grows the counter to
  2,044,653 bits, Rocq's counted crossing. Each about 2 s in the macro,
  peaks 0.59 to 0.65 GB (0.24 GB).
- So the end sweep is not kept compact here: the train becomes explicit
  small runs, as in Rocq's 1.59 million runs, and stays under about
  0.7 GB, since no run is written as a number larger than the counter.

## The goal on a 12-core machine

The Rocq session ran `bb/l3c10bound-615501.sh` on its machine (macOS,
Apple silicon, 8 performance and 4 efficiency cores, 24 GB, stack limit
65520 KB) with slc built from `d7f3cc37`, the machine otherwise idle,
one run each, as it reported them:

| workers | result | wall | user | max RSS of one process |
|---|---|---|---|---|
| 12 | PASS | 4:16 | 1,459 s | 7.48 GB |
| 8 | PASS | 4:59 | 1,463 s | 7.60 GB |

- With 12 workers its 1 s samples of the whole process group peaked at
  about 7.2 GB in all; one process reached about 7 GB late in the run,
  with 3 processes left. Under Linux here the largest process of the
  same goal measures about 3.2 to 3.3 GB. Which process or piece that
  is, and why it differs, has not been looked into.
