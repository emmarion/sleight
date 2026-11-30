# Notes on the CHILD climb over a compact cascade (`bb/l3c10-ctrain.sl`)

These notes are a session's account of the code on this branch and of
its measurements. They may be wrong in places; the measurements are
single runs on a shared 4-core, 15 GB container unless stated.

## The CHILD's reach (`reach-c`)

- `bb/l3c10-ctrain.sl` holds `reach-c`, `c-child-h`, `try-resume-h`
  and the c10 run over them (`c10-ent-h` to `c10-run6`). The goals load
  it after `bb/l3c10-atrain.sl`, since `reach-c` calls `mac-chainx`
  (`bb/l3c10-tlaw.sl`), `c-fdesct` and `c-wr-c` (`bb/l3c10-ctok.sl`).
- Its cascade (`c-casc-t`) checks the register as `c-casc` does
  (`casc-q`, `bb/l3c10-uniform.sl`), writes the whole descent with
  `c-fdesct q` (one token run of `q - 1` blocks over the first level's
  explicit runs), and makes the three blocks nearest the head explicit
  again (`peel-n`, through `rns-peel`); it falls back to `c-dlev q`
  where `c-fdesct` refuses. The M9 moves that follow seem to read those
  three blocks before the walk starts.
- After the cascade, a move tries `c-wr-c` before `c-move9-at` while
  one of the first 8 items of the left runs is a token run, and the
  climb tries `mac-chainx` (the train climb through `cx-train` and
  `train-chk`) in place of `cl-run` and `rd-batch` while one of the
  first 3 items after the register's runs (the `LmR`'s right runs) is a
  marker train. Otherwise it is the reach as before.
- This is not Rocq's structure: lin3s16's `try_childTF_v` climbs the
  gaps from the index (`chainGT`, `trainJ`) without writing the
  descent, the walk or the sweep on the tape. Here the moves are still
  simulated, with the descent and the walked markers kept as a token
  run and a marker train.

## ABSORB over folded markers (`mac-absorbf`)

- Index 41 of `s15-lm` is `mac-absorbf`, which first folds the first
  chain of explicit regular markers on the right side (`rg-fold`,
  `rg-chain`: `0^G 1^6` with `G + 2 = 2^(2q+3)`, `q >= 2`, levels
  falling by one) into marker trains, runs ABSORB over `ax-one2`
  (`ax-train`, else `cx-unf` and `af-one`), and then unfolds what is
  left of those trains (`rg-unf`, which stops at the chain's untouched
  rest, found with `slot-eq`, at a token run, or at a train above the
  chain's top level). With fewer than 64 markers folded, more than
  90,000 (`af-loop` has a fuel of 100,000 steps), or a refused run, it
  is `mac-absorb3` as before. A fold never merges into a train that was
  there before.
- In scratch runs over the scripts of pieces 22 and 24 to 30, every
  move at index 41 gave a configuration equal (`rq-eq`) to
  `mac-absorb3`'s. The time in those moves went from about 76, 73,
  65, 62 and 68 s (pieces 24 to 28) to about 5, 6, 5, 5 and 67 s; in
  piece 28 the fold seems not to apply to its large ABSORB, which this
  session has not looked into.
- The same fold in front of `mac-chainx` for index 40 (CHAIN) gave the
  configuration of `mac-chain3g` at the first move of piece 24 (72 s
  against 5 s) but not at move 566 of piece 22, with either starting
  CHAIN state, so index 40 is `mac-chain3g` as before.

## The checkpoint decoder (`dec-num`, `bb/l3c10-bstr.sl`)

- `dec-num` counts the number's nonzero bytes (`nz-len`) and decodes
  them by halves (`dec-nk`, below 64 bytes by Horner's rule as before,
  `dec-nk1`), with `BNk` (a prefix of digits and its value) and
  `P255` (the power of 255) and the lemmas `bnk-cat`, `p255-add` and
  `bnk-num`; `BNum` and `GenC` are unchanged.
- In a scratch run, decoding the seven `kM` checkpoints took about
  10 s user in all, against about 92 s with the digit-by-digit
  decoder, whose time seemed to go mostly to the GC.

## Checks

- In scratch runs of the CHILD moves at 10,558 and 32,552 (moves from
  `g24`, the first moves of pieces 26 and 28), the configuration it
  gives printed (`show-cfg`) to the same text as with the explicit
  reach, byte for byte. That the two agree elsewhere rests on the
  goals' checkpoint comparisons passing.
- Move 10,558: about 12 s user and 0.5 GB, against about 150 s and
  7.4 GB with the explicit reach (whose climb, one `cl-step` per
  marker, took about 110 s, and its 1.25 million M9 moves about 7 s).
  Move 32,552: about 10 s and 0.68 GB, against about 190 s and 7.4 GB.

## Measurements

Each goal under `/usr/bin/time -v` with `OMP_NUM_THREADS=3`, alone, one
run each (the 10^615501 base figures are the caller's run of
`425e771a`):

| goal | this code | base |
|---|---|---|
| `bb/l3c10bound-615501.sh` | PASS, 15:04 wall, 2,442 s user, 3.31 GB | PASS, 24:05 wall, 3,483 s user, 7.47 GB |
| `bb/l3c10bound-261160.sh` | PASS, 15:39 wall, 2,552 s user, 2.86 GB | |
| `bb/l3c10bound-110012-bstr.sh` | PASS, 11:36 wall, 1,962 s user, 2.85 GB | |
| `bb/l3c10bound.sl`, `--goal proved` | PASS, 91 s user, 0.65 GB | |

## Pieces of the 10^615501 goal

Each piece of the goal's compiled program run alone by index, three at
a time in the goal's order, under `/usr/bin/time` (wall s / peak GB):

| pieces | wall s / peak GB |
|---|---|
| 0-9 | 55/0.40, 87/0.27, 97/0.27, 100/0.24, 115/0.24, 110/0.24, 134/0.22, 72/0.21, 63/0.19, 73/0.16 |
| 10-19 | 54/0.14, 57/0.13, 62/0.13, 64/0.11, 66/0.09, 66/0.08, 69/0.08, 68/0.08, 70/0.07, 88/1.68 |
| 20-31 | 57/1.25, 100/1.56, 55/3.05, 18/2.29, 133/2.56, 58/2.23, 77/2.97, 63/3.04, 130/1.11, 70/0.39, 66/0.32, 92/0.59 |

- About 2,450 s user in all. The `native-compute` runs them longest
  first by these times (6, 24, 28, 4, ...).
- A list-scheduling simulation with these times (which were measured
  three at a time, so twelve at a time may be slower) gives about
  220 s for the pieces with 12 workers, with at most about 13 GB in
  use at once if each piece held its peak throughout; the sum of the 12
  largest peaks is about 22.7 GB. Twelve workers could not be run here.
- Piece 24 is mostly its first move, a CHAIN (index 40) of about 72 s,
  and piece 28 its last, an ABSORB of about 54 s that `mac-absorbf`
  leaves to `mac-absorb3`.
