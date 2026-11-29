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
  starts, each at about 7 to 7.5 GB in the runs here, held for the
  piece's whole run. The order runs 28 first and 26 last so that the two
  seem not to overlap. On this machine a run of the 10^615501 goal with
  four workers had piece 28 killed for lack of memory (with pieces 24,
  30 and 31 beside it); with `OMP_NUM_THREADS=3`, which lowers the number
  of workers (MANUAL.md, `Exec`), it passed. On a machine with more
  workers the two might overlap.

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
