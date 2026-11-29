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

## Measurements

- `bb/l3c10bound.sl` after the load list, with `--goal proved`: PASS,
  77.4 s user (78.2 s for the base `45b756e9` run side by side), 0.76
  GB peak (0.75 GB).
