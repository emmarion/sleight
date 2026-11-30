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
| `bb/l3c10bound-615501.sh` | PASS, 19:22 wall, 3,041 s user, 3.49 GB | PASS, 24:05 wall, 3,483 s user, 7.47 GB |
| `bb/l3c10bound-261160.sh` | PASS, 18:14 wall, 2,897 s user, 3.45 GB | |
| `bb/l3c10bound-110012-bstr.sh` | PASS, 11:34 wall, 1,913 s user, 3.44 GB | |
| `bb/l3c10bound.sl`, `--goal proved` | PASS, 90 s user, 0.65 GB | |
