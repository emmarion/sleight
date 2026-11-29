# Notes on token runs in the c10 configuration (`c10-ctok`)

These notes are a session's account of the code on this branch and of
its measurements. They may be wrong in places; the measurements are
single runs on a shared 4-core, 15 GB container unless stated.

## The token run

- `Rn` (`bb/rle.sl`) has a second constructor,
  `MkRt fwd k v a c pre b post`: `k` blocks, block `i` being the runs
  `pre`, then a run of `b` of length `v_i`, then the runs `post`, with
  `v_0 = v` and `v_(i+1) = a v_i + c`. With `fwd` `BTrue` block 0 is
  nearest the head, otherwise block `k - 1` is.
- `Den` unfolds it through `Trn`, a relation on bits (`TnF` for the
  forward order, `TnB` for the other), so a configuration with token
  runs denotes the same tape as its explicit expansion. `den-fn` and
  `den-ex` cover it, so `Rch` and every macro type are unchanged.
- `Hd rn t x` (the bits of one item over a tail) and `den-uncons` /
  `den-recons` let list code carry an item it does not inspect;
  `trn-cat` and `hd-cat` give the tail-append law it needs.
- `Itr a c k v w` is the value after `k` steps; `trn-near` (backward
  order, nearest block) and `trn-far` (forward order, farthest block)
  split one block off.

## How existing code treats it

- Code that reads only the ends never meets it. Code that would read
  into it treats it as any shape it does not handle: a macro or parser
  fails there (an `else` branch on each `MkRn` match), a head pusher
  conses the new run in front of it, and `rapp`, `push-runs`, `padr`,
  `rnorm` and `rnorm-pre` carry it through unchanged.
- `rpop` reads through it with `rv-list` / `rv-blk`, a view that
  unfolds only the block holding the first nonzero run (by recursion
  on the list and then on the block count).
- The structural equalities compare it field by field (`rn-same`,
  `rns-same`, both now in `bb/rle.sl`, used by the others at a token
  run).
- `rtrim` and `rsum` take a `Fln` proof that the list has no token run;
  the two span checks get it from `flat-dec` and fail without it.
- `show-runs` prints a token run as `2 fwd k v a c b`, the length and
  runs of `pre`, then the length and runs of `post`.

## FDESCB

- `c-fdescb` (`bb/l3c10-ctok.sl`) is the whole blank-frontier descent
  of `phi_O(q, s)` (`q >= 3`, right side blank after the register) in
  one move, after lin3s9's `try_fdescB`. It parses and checks the
  register as `c-dlev` does, builds the closed-form descent `Dsc` of
  `q - 1` levels in erased code only (`dsc-ex`), and writes the stack
  as the first level's explicit runs under one forward token run of
  `q - 2` blocks `0 11 0 1^(v_i)`, `v_0 = 128 = 2^7`, `v_(i+1) = 4 v_i`.
- `dsc-trn` turns the inner levels of a `Dsc` into that token run:
  `lvl-val` shows that a level of index `j` at `s = 2 Top(j)`, `n = 2`
  pushes `2^(2j+3)` ones (from `top-pow`), and `pow2-mul` gives the
  factor 4 between levels. The step count and the run come from
  `dch-mk` and `dch-run`, as for `c-dlev`.

## WALKN over a token run

- `c-wr-c` (`bb/l3c10-ctok.sl`) is WALKN's walk to the stack's end
  (`c-wr` with `ret` `BFalse`) over a stack that may hold forward token
  runs of blocks `0 1^t 0 1^(v_i)`, `t >= 2`, `v_0 >= 2`, `2a + c >= 2`.
- `stk-all-c` collects the walked items, each an explicit token or such
  a token run, with the erased token list (`TkC`, `tkl-ls`) and the
  `Ls` relation the walk proof (`wk-ok`) uses unchanged.
- `rv-run-c` pushes an explicit token as `rv-run` does, and a token run
  as one backward token run of blocks `0^(v_i - 2) 111 0^(t-2) 111`
  with `w -> a w + (2a + c - 2)` (`ss-step`, `mul-ss`). `rv-node`
  proves the walk of one token run by induction on its blocks, two
  token steps (`wk-tok`) each, through `WkS`, a walk to a given rest of
  the stack (`wks-cat` joins it to `Wk`).
- It handles only the block shape FDESCB writes (one constant token
  before the varying one); other shapes stop the walk there, as any
  non-token does.

## The probe

A `Program` harness outside the repository (the probe's
`probe-h.sl` with three more indices: 43 `c-fdescb`, 44 `c-peel`, 45
`c-wr-c`), over the load list of `bb/l3c10bound-110012-bstr.sh` with
`bb/l3c10-ctok.sl` after `bb/l3c10-uniform.sl`, from the byte-string
form of `bb/l3c10-bstr-data/q10597.sl`, with the order
45 39 20 23 24 26 1 28 42 30 43 137 40 33 41 0 44 (35 before 0 after
CHAIN8V or ABSORB8), that is the probe's order with 45 for 6, 43 before
the capped FDESC6 and 44 last. Move numbers count from the checkpoint
(move 10,597 of the probe's numbering).

- Move 10,634: FDESCB of `FO182725/tE` in about 0.34 s (the explicit
  run took 179 capped FDESC6 moves and about 9 GB). The left side then
  holds one token run of 182,723 blocks.
- Move 10,737 (the explicit run's move 10,914, 178 moves earlier
  here): `c-wr-c` walks about 1.0 million runs, the token run among
  them, in about 0.13 s. Plain WALKN stops at the token run, and the
  run then seems to read the stack one block at a time.
- 1,000 moves (to move 11,597) take about 216 s of CPU in all, at a
  peak RSS of about 0.5 GB: 905 M9 (178 s), 39 WALKN (5.7 s), 54
  SWEEP3, one ITERV and one FDESCB. PEEL never fires.
- 6,000 moves (to move 16,597) take about 1,367 s of CPU, still at
  about 0.50 GB: 5,384 M9 (1,171 s, of which 300 moves of over 1 s
  take 1,099 s), 256 WALKN (34 s), 358 SWEEP3 (12 s). The backward
  token run still has 182,573 blocks at the end.

## The next wall

- After the walk the backward token run is on the right, behind about
  0.47 million runs of walked explicit tokens. The run seems to go
  back and forth: about every 230 moves `c-wr-c` walks the explicit
  part of the stack to the right and an M9 move of about 7 s brings it
  back, and the token run loses about one block every 38 moves (182,718
  blocks at move 10,967, 182,702 at move 11,597), read through by
  single steps. At that rate the token run alone would seem to take of
  the order of 7 million moves.
- The 7 s M9 moves seem to come from reading the nearest block of a
  backward token run, whose value needs `it-run` over all its blocks
  (about 182,700 multiplications of numbers up to about 365,000 bits).
- lin3s9's log has a CHAIN of the level-9 register over the walked
  182,725-marker train here (1,202 s there). CHAIN8V (index 40) does
  not fire in this run. A CHAIN over a token run seems to be the next
  macro to port.

## Measurements

Shared 4-core container, quiet, single runs unless stated; the base is
`45b756e9`.

| check | this code | base |
|---|---|---|
| `bb/l3c10bound.sl`, `--goal proved` (two pairs side by side) | PASS, 77.4 s and 79.9 s user, 0.76 and 0.67 GB | PASS, 78.2 s and 77.1 s user, 0.75 GB |
| `bb/l3c10bound-110012-bstr.sh` under `/usr/bin/time -v` | PASS, exit 0, 7:46 wall, 1,746 s user, 3.44 GB | PASS, exit 0, 8:31 wall, 1,881 s user, 3.44 GB |

The two load lists' warnings seem the same as the base's, apart from
two shadowing warnings that moved from `bb/l3c10-child.sl` to
`bb/rle.sl` with `rns-same`.
