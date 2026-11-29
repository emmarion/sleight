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

## The marker train

- `Rn` has a third constructor, `MkRg p M`, after Rocq's `TReg p0 M`
  (lin3s11_tape.v): the `M` markers `0^(g_p) 1^6` for `p`, `pred p`,
  and so on down, nearest the head first, `g_p + 2 = 2^(2p+3)`, which
  seems to be Rocq's `6 L_p` (`gap_pow`). The `pred` is Rocq's
  `Nat.pred` (`Prd`), so every `MkRg` has a denotation.
- `Den` unfolds it through `Trg`, a relation on bits (`TgZ`, `TgS`).
  The gap is stated with `Double` and `Pow2` rather than through `Top`,
  since `bb/rle.sl` loads before `bb/l3phi.sl`, where `Top` is.
  `trg-ex`, `trg-fn` and `trg-cat` give it the laws `Trn` has, and
  `den-ex`, `den-fn`, `den-uncons`, `den-recons`, `hd-ex`, `hd-fn` and
  `hd-cat` cover it.
- `rg-blk` is Rocq's `unfold1` for the nearest marker: it computes
  `g_p` with one `shl` and returns the runs `0^(g_p) 1^6` in front of
  `MkRg (pred p) (M - 1)`, or of nothing when `M = 1`. `rv-list`
  (so `rpop`) and `rns-peel` read the marker train through it, so a
  read of its near end seems to cost a few operations on numbers of
  about `2p` bits, whatever `M` is.
- `rn-same` compares `p` and `M`; `show-runs` prints `3 p M`;
  `stk-all-c` stops at it, as at any item it does not walk.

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
  runs of `pre`, then the length and runs of `post`, and `rd-runs`
  (so `rd-cfg`) reads both node syntaxes back. Its nesting fuel is the
  length of the string it reads, which seems always to be enough for
  printed input. In a scratch test (not committed) a configuration with
  a nested token run and two marker trains printed, read back and
  printed again to the same text.

## FDESC with a token run (`c-fdesct`)

- `c-fdesct K` (`bb/l3c10-ctok.sl`) is `K` levels (`2 <= K <= q`) of the
  frontier descent of `phi_O(q, s)` in one move, after lin3s14's
  `try_fdescS`: it parses and checks the register as `c-dlev` does,
  builds the closed-form descent `Dsc` of `K` levels in erased code only
  (`dsc-ex`), and writes the stack as the first level's explicit runs
  under one forward token run of `K - 1` blocks `0 11 0 1^(v_i)`,
  `v_0 = 2^(2r+5)` (`r = q - K`, the level it stops at),
  `v_(i+1) = 4 v_i`. The right side need not be blank: the gap the
  descent uses comes from the right runs as in `c-dlev` (`rest-take`).
- `dsc-fin` (`bb/l3c10-uniform.sl`) is that common tail of `c-dlev` and
  `c-fdesct`: given the descent's `Dsc`, its stack and the numbers
  `nout`, `so` and `g`, it takes the gap and builds the move.
- `g`, the cells the descent adds (Rocq's sum of the levels' budgets),
  is computed in closed form rather than level by level: `dsc-trn` also
  gives, for the inner levels, `3 h + v_0 = 4 v_f` (`D3`, `X4`) with
  `g_inner = h + 4 (K - 1)`, so `c-fdesct` needs two `shl`, one
  subtraction and one division by 3, plus the top level's
  `12 + 3 s`. This seems to be what lin3s14's `fdescS` sums with
  `flevelB10`.
- `dsc-trn` turns the inner levels of a `Dsc` into that token run:
  `lvl-val` shows that a level of index `j` at `s = 2 Top(j)`, `n = 2`
  pushes `2^(2j+3)` ones (from `top-pow`), and `pow2-mul` gives the
  factor 4 between levels. The step count and the run come from
  `dch-mk` and `dch-run`, as for `c-dlev`.
- `c-fdesc-t` is `c-fdesct (q - 1)`, the whole descent but the last
  level. Rocq's `fdescS` instead stops where its budget runs out; here a
  descent whose gap does not fit is refused, and the capped FDESC6 takes
  it as before.

## WALKN over a token run

- `c-wr-c` (`bb/l3c10-ctok.sl`) is WALKN's walk to the stack's end
  (`c-wr` with `ret` `BFalse`) over a stack that may hold forward token
  runs of blocks `0 1^t 0 1^(v_i)`, `t >= 2`, `v_0 >= 2`, `2a + c >= 2`.
- `stk-all-c` collects the walked items, each an explicit token or such
  a token run, with the erased token list (`TkC`, `tkl-ls`) and the
  `Ls` relation the walk proof (`wk-ok`) uses unchanged.
- `stk-all-c` takes a token run only in the shape `c-fdesct` writes: blocks
  `0 11 0 1^(v_i)`, `v_(i+1) = 4 v_i`, `v_0 = 2^(2q+3)` for some `q >= 1`
  (found from the bit length of `v_0` and checked with `shl`). Other
  shapes stop the walk there, as any non-token does.
- `rv-run-c` pushes an explicit token as `rv-run` does, and a token run
  of `k` blocks as the marker train `MkRg (q + k - 1) k`. `rv-node`
  proves the walk of one token run by induction on its blocks, two
  token steps (`wk-tok`) each, through `WkS`, a walk to a given rest of
  the stack (`wks-cat` joins it to `Wk`), as a backward `Trn` with
  `w -> 4 w + 6`; `trn-trg` turns that into a `Trg`, one marker at a
  time (`trg-snoc`), with `gap-next` (`pow2-mul`, `mul-ss`) for
  `g_(p+1) = 4 g_p + 6`.

## The probe

A `Program` harness outside the repository (the probe's
`probe-h.sl` with three more indices: 43 `c-fdesc-t`, 44 `c-peel`, 45
`c-wr-c`), over the load list of `bb/l3c10bound-110012-bstr.sh` with
`bb/l3c10-ctok.sl` after `bb/l3c10-uniform.sl`, from the byte-string
form of `bb/l3c10-bstr-data/q10597.sl`, with the order
45 39 20 23 24 26 1 28 42 30 43 137 40 33 41 0 44 (35 before 0 after
CHAIN8V or ABSORB8), that is the probe's order with 45 for 6, 43 before
the capped FDESC6 and 44 last. Move numbers count from the checkpoint
(move 10,597 of the probe's numbering).

- Move 10,634: `c-fdesc-t` on `FO182725/tE` in about 0.34 s (the explicit
  run took 179 capped FDESC6 moves and about 9 GB). The left side then
  holds one token run of 182,723 blocks.
- Move 10,737 (the explicit run's move 10,914, 178 moves earlier
  here): `c-wr-c` walks about 1.0 million runs, the token run among
  them, in about 0.15 s, and leaves the marker train
  `MkRg 182724 182723` on the right. Plain WALKN stops at the token
  run.
- Over 6,000 moves (to move 16,597) the probe picks the same index at
  every move as the base `86473f2b` does (which writes a backward token
  run there), and the marker train has 182,573 markers at the end, as
  the base's token run has blocks. CPU and memory are under
  Measurements.

## The probe with `mac-chainx`

The same harness over the goals' load list (with `bb/l3c10-tlaw.sl`)
and index 46 `mac-chainx` before 40 in both orders, from the same
checkpoint, single runs, alone.

- Move 10,739: `mac-chainx` on `FO251050/tE` in front of `0^G 1^6`
  (`G + 2` not a power of 2) and `MkRg 182724 182723`, in about 11 s
  user: the list step for the first marker, the fold of the next one
  into the train, one `cx-train` over 182,722 markers, and a marker
  step for the last. It leaves `FO433774/tE` in front of
  `0^30 1^6 0^6 1^6 ...`, which seems to be what lin3e47's notes report
  for the same place. Plain
  `mac-chain3g` fails there (`zjump` takes only `b = pDp`, and the list
  step does not seem to read past the train).
- The probe ran to move 32,553 (21,956 moves) in 908 s user, about
  41 ms a move, and was stopped by its 11.5 GB guard during move
  32,554. No other move took `mac-chainx`.

## The probe with `c-fdesc-t` before CHILD and DEATH

The same harness (index 43 now `c-fdesc-t`), from the text checkpoint
of move 32,553 (in the session's scratchpad), with the order
45 39 20 23 24 26 1 28 43 42 30 137 46 40 33 41 0 44 (35 before 0
after CHAIN8V or ABSORB8), that is 43 moved before 42 and 30. Single
runs, alone.

- Move 32,554: `c-fdesc-t` takes all but the last level of the
  frontier register (`FO` at level about 250,000) in about 0.46 s,
  leaving a token run of 250,023 blocks on the left (`v_0 = 128`) and
  the gap's rest on the right. DEATH (index 30) then fires on the small
  register in about 2 ms, and `c-wr-c` walks the token run in about
  0.18 s.
- The probe then ran to move 368,972 (358,375 moves from the
  checkpoint) in about 969 s user, about 2.7 ms a move, with a peak RSS
  of about 1.2 GB. By index: M9 (0) 292,244 moves, 252 s; ABSORB (41)
  483 moves, 109 s, at most 58 s; ITER-V (33) 51 s; CHILD (42) 102
  moves, 49 s, at most 13 s; capped FDESC6 (137) 43 s; `mac-chainx`
  (46) 275 moves, 25 s; `c-fdesc-t` (43) 240 moves, 1.1 s.

## The ABSORB over the train (`bb/l3c10-atrain.sl`)

What follows seems to be lin3r17's `trainStepA` with `trainStepA_abRun`
and `trainStepA_items`, its soundness checked by elaboration. The goals
load the file after `bb/l3c10-tlaw.sl`.

- `step-a` is one ABSORB marker from a `StepCore`, after lin3s8's
  `absF_sound`: from `Phi F s X (Tt1)`, `InvB Q (s + 1) D pDp` (`Q >= 2`),
  `StepCore Q (s + 1) (Gm + 4) kr rho2 D2` and the right tape
  `0^Gm 1^6 0000 y`, it gives the `Run` of `3 kr` ones, the next family
  and `Phi F2 s2 Y (Tt1)` reading `y`, with `rho2 = s2 + 1`. It needs no
  runtime check. The `kr - 1` rounds are `rdk-of`, their zeros
  (`Gm - 2`) come from `gap-eq` (shared with `step-w`) through
  `phi-cw2` on the block of `s`; the contact round is `conj`, its four
  blanks `c-four`, and its run `ct-core`, the erased part of `ct-run`.
  `kr >= 1` follows from the gap; `rnd-dp` is Rocq's `blk_dec1` with
  `decy_cellsW` (the round of a word `u ++ [y; pDp]`, `u ++ [y]`
  frozen-free, has no carry out and one cell more), used both for the
  block of `s` and for the contact. `fam-next` (`bb/l3c10-tlaw.sl`) is
  the next family's `Phi` and `Ap3`, shared with `step-w`.
- `rsa-run` folds `step-a` over a train's `Rsc` and a `Trg` whose first
  four zeros are already eaten (`Rp (BFalse) n4 rc rcf`), as `rsc-run`
  does for CHAIN; `pow2-ge4` gives the four zeros of each next marker
  and `trg-4` those after the train.
- `ax-train` takes `0^Gm 1^6 MkRg p M` at the head of the right runs,
  with `Gm + 4 = g_(p+1)` and the block of `V = s + 1` ending in `pDp`
  (`wr-v` reads that off either form of `Wr`), and crosses the explicit
  marker and `k = min(M - 1, p)` markers of the train when `train-chk`
  accepts, as Rocq's `sstepA` does. It leaves `0^(g_(p-k) - 4) 1^6` and
  `MkRg (Prd (p - k)) (M - k - 1)`. The closed form after the train
  (`reg-t`, `word-of-t`, the count of ones) is `tr-close`, shared with
  `cx-train`; the next `Fs` comes from `fs-w`.
- `af-loop-of` (`bb/l3c10-blklaw.sl`) builds the ABSORB loop over a
  given step, `ab3-run-of` the ABSORB move over a given loop; `AfOk`
  carries the family's level, so that a step may cross several markers.
  `af-one` is the old step (`af-step`, else `am-slow`), `ax-one` tries
  `ax-train` first. `mac-absorb3` is ABSORB over `af-one`,
  `mac-absorbx` over `ax-one`, index 47 of `s15-lm`.
- Departures from Rocq: none that this session found. As in `sstepA`, a
  refused train step falls back to the marker step.

## The ABSORB wall at move 368,973

- With index 41 (`mac-absorb3`) the ABSORB at move 368,973 took 365 s
  and the next move, ABSORB again, 430 s; RSS reached about 7.3 GB. The
  right side then holds about 850,000 runs. A stack sample with `gdb`
  every three seconds or so (63 samples, from the text checkpoint of
  move 368,972) put all of them under `af-loop` / `af-step`: about half
  in the minor collector scanning the stack (`caml_oldify_local_roots`,
  the loop recursing once per marker), most of the rest in `zjump`'s
  arithmetic (`vjump`, `vwalk`, `vdig`), and a few in `ct-run`'s strips
  reading the marker train `MkRg 250024 250023` one marker at a time
  (`rpop`, `rv-list`, `rg-blk`). In a scratch run (not committed) of
  `mac-absorbx` with its refusals made distinct, the loop took the
  1,022 explicit markers in front of that train one at a time and then
  the train in one `ax-train` step.
- With index 47 (`mac-absorbx`) tried before 41, the same move took
  about 18 s and left the right side with 887,977 runs, as many as the
  two moves of index 41 did.
- A text checkpoint of move 368,972 (about 158 MB) is in the session's
  scratchpad, not in the repository.

## The probe with `mac-absorbx`

The same harness, its own dispatch replaced by `s15-lm`, over the goals'
load list, with the order 45 39 20 23 24 26 1 28 43 42 30 137 46 40 33
47 41 0 44 (35 before 0 after CHAIN8V or ABSORB8), that is 47 before
41, from the text checkpoint of move 368,972. Single runs, alone; the
second picks up from a text checkpoint of the first.

- To move 768,972: 2,987 s user in all, about 7.5 ms a move, peak RSS
  about 0.74 GB. Index 47 took 552 moves, 15 s in all; the slowest move
  was `mac-chainx` at move 368,976 (58 s). From move 768,972 to move
  2,768,972: 8,349 s user, about 4.2 ms a move, peak RSS about 1.56 GB,
  no move over 1 s. Most of the CPU seems to be the harness's own work
  between moves (M9 took 1.81 million moves and 139 s).
- No wall within those 2.4 million moves. Text checkpoints of moves
  768,972 and 2,768,972 (about 9 MB each) are in the session's
  scratchpad.

## The span at the probe's positions

The bound the goals state is the span of `span-all`: the tape's length
without its blank ends, which no run of `t` steps can exceed beyond
`t + 1` (`span-bound`). For a probe configuration it was computed here
by a Python script outside the repository, from the text checkpoint,
with a marker train `MkRg p M` counted as `sum (g_q + 6)` and a token
run from its closed form; `span-all` itself refuses token runs and
marker trains, so no goal states these numbers yet.

| move | log10 of the span |
|---|---|
| 368,972 | about 261,160.68 |
| 768,972 | about 615,501.88 |
| 2,768,972 | about 615,501.88 |

- At move 368,972 the register sits at level about 251,048 (in front
  of explicit markers of levels 251,047 down to 250,025, then
  `MkRg 250024 250023`), and the span is about that of busycoq's
  counted bound 10^261160 (lin3c5, `2^867555`), whose reach starts at
  the newborn of climber 63 at level 251,048. This session has not
  checked that the two configurations are the same.
- At move 768,972 the longest run has 2,044,653 bits, which seems to
  be the block that bb6-notes' STATUS.md names as the next bound
  (about 10^615,501).

## The wall at move 32,554 with 43 after 42 and 30, profiled

Text checkpoints (`show-cfg`, read back by `rd-cfg`) of moves 32,500,
32,548, 32,551 and 32,553 of this run are in the session's scratchpad,
not in the repository; the one of move 32,548 is about 1.2 GB, mostly
big numbers on the right. The profile is a stack sample with `gdb`
every two seconds or so, from those checkpoints, one move at a time;
the attributions below are this session's reading of the samples.

- DEATH (`c-death-u`) at move 32,554: within about 30 s the samples
  are all in `death-tail`, under `m-death`, which builds the target
  configuration's death train explicitly: one run pair per level, each
  run a number of about `2j` bits at level `j`, so about `P^2` bits in
  all, with `P` the register's level (in the hundreds of thousands
  here). RSS passed 11 GB before the target was complete. After it,
  `c-dlev` would write the descent explicitly as well (`dsc-run`).
  Rocq's `try_death` (lin3m2_rcfg.v, `deathRuns`) also writes the
  death train run by run, in 0 steps; lin3s9 seems to have run it with
  `nz.ml`'s compact integers, and lin3s16's DEATH_B met only a small
  register, after FDESC_S had written the descent as a left node
  (lin3s14). Here DEATH fires one move after a capped FDESC6 (index
  137) took 1,024 levels of a frontier register whose right side is not
  blank, so FDESCB (index 43) does not apply.
- CHILD (`c-child-h`) at move 32,552, 147 s and the 7.2 GB peak: about
  30 s are `dsc-run` (via `reach-c`, `c-casc`, `c-dlev`), during which
  RSS grows from 0.5 GB to 7 GB, which seems to be the explicit death
  cascade of the child; the rest is `cl-loop`, one `cl-step` per marker
  of that cascade (`zjump`, `vjump`, `vwalk`, `vdig`, and `maxs-run` /
  `top-run` at each step). Rocq's lin3s15 reads the gaps from the index
  (`chainG`) rather than building them, and lin3s16 climbs them with
  lin3r14's `trainChk` (`try_childTF_v`).
- ABSORB (`mac-absorb3`) at move 32,549, 54 s: `af-loop`, one `af-step`
  per absorbed marker (about 43,000 here), each with `zjump` /
  `vjump` / `vwalk` over the register's digits and `maxs-run`. The
  markers are explicit runs on the right. Rocq's train-level ABSORB
  (lin3s16, lin3r17) takes a TReg node.
- Reading the 1.2 GB checkpoint with `rd-cfg` takes about 70 s
  (`dcnt`, `str-nat`), the 160 MB one about 10 s.

So the three seem to share one cause: a death cascade or descent of a
register at a large level is written as explicit runs (`dsc-run`,
`death-tail`), and the climbs over it walk it marker by marker. The
shape it would take as a node seems to be the marker train `MkRg`
(Rocq's TReg) once walked, or a token run before. Nothing here
implements that yet.

## The register law (`bb/l3c10-tlaw.sl`, part of step 2)

The goals load the file after `bb/l3c10-junc.sl` (and `bb/l3c10-ctok.sl`
right after `bb/l3c10-uniform.sl`), since `s15-ent` (`bb/l3c10-far2.sl`)
calls `mac-chainx`. What it holds seems to be the parts of lin3r13_tlaw.v
that do not depend on `fastStep8` itself, stated in Rocq's coordinate
`T = 3 rho - D`:

- `InvB P rho D b` is lin3s7's invariant: a block `w ++ [b]` (`Cat`)
  that is the `PBlk` of `rho` at `P` levels, `w` frozen-free (`Nfw`),
  `D` its `Sdw`, and `b` `pDp` or `pD` (`Bd b bD`, with Rocq's `bD`).
  `PBlk` with `Nfw` seems to stand for Rocq's `okW` here.
- `StepCore P rho G k1 rho2 D2` is lin3s8's `StepCore`: the words
  before and after the jump (`PBlk`), `rho2` the `PBlk` of the jumped
  word with `pDp` appended, and the cell relation
  `3 k1 + cellsW W' + 2 = G + cellsW W` with `Cw` as Rocq's `cellsW`
  (`Dig2`'s two digits summed). The two side conditions `6 <= G` and
  `1 <= k1` are not in it.
- `stepcore-t` is `fastStep8_T` from `StepCore` (Rocq's proof goes
  through `fastStep8_core`): `T + bD b = (G + 2) + U` and
  `T2 = 4 U`. `stepcore-inv` is the `InvB (S P) rho2 D2 pDp` half of
  `stepW`. They use `trel` (`T_rel`), `cw-nf` (`cellsW_nf`) and
  `inv-cb` (`cellsW W + bD b + 2 P = D + 4` under `InvB`).
- `Rsc` is a run of `StepCore`s over the gaps of a regular train
  (`g_p + 2 = 2^(2p+3)` as in `Trg`, then `Prd p`), and `rsc-t` is
  `fsRun_T` for it: a `Ttr`, the `InvB` at the end and Rocq's
  `lastB` (`Lst`).
- `Ttr p M T T2` is `tFold` over `regGaps p M`, and `ttr-closed` is
  `tFold_reg` with `tSub_closed` in N: for `M + e = p + 1`,
  `4^M T = T2 + 2^(2e+5) S` with `S16 M S`, `S = sum_(i<M) 16^i`, which
  seems to be Rocq's `tSub p M = 2 4^(p+3-M) S`. `s16-closed` gives
  `15 S + 1 = 16^M`, `s16-run` computes `S` with one division, and
  `reg-t` is `regT`: the `T` after the train, from one `shl`, one
  division by 15 and one subtraction.
- In a scratch test (not committed), `reg-t` agreed with a step-by-step
  `Ttr` on four small trains under `comptime-match`.

- `critb8` is lin3s8's canonicity criterion, after `critb8_ok`: for an
  erased frozen-free word `W` of `P` pairs with `Hp W 0 h` (so Rocq's
  `Tv W = 4 h`) and `Sdw W D`, from the numbers `P`, `h` and `D` it
  either gives `PBlk P rho W` for some `rho` (`OcY`) or fails (`OcN`).
  It tries the levels `k .. k + 3`, `k = log2(D + 7) / 2 + 1`, as Rocq
  does; the level is not certified and seems not to need to be.
  `critbh` is `critbH`: it reads the low `k` pairs off `h mod 4^k`
  (`low-dec`, with `hp-inj` for Rocq's `lowW_eq`), checks them with
  `okr` (Rocq's `okb` and `okb_ok`, giving a `PBlk` of the low word),
  and, when `k < P`, checks that the top low pair is not `pA` and that
  `D + 7 <= 4^k`, and lifts the low block to `W` with `okw-crit`
  (`okW_crit`). `okr` also checks `v <= Top n` at a non-`pA` pair, which
  Rocq's `okb` does not; it seems always to hold for a canonical rest.
- `okw-crit`'s arithmetic is `crit-bnd` (the rest above a lifted pair
  has value `< Top n`, from `tv-rel`, the digit bound `hp-bnd2` and
  `top-pow`). `P4 k Q` is `Q = 4^k`; `hp-acc`, `hp-lt` and `hp-shift`
  split an `Hp` value at a pair boundary.
- `Jb M M2 z` is the jump at the block `M` of pairs that the jump level
  starts (Rocq's three shapes, in the coordinate of `Hp` values): `JbB`
  and `JbA` are `dec_val`'s `pB -> pD`, `pA -> pC`; `JbR` is `bor_val`'s
  `pB :: pD^c ++ [x] -> pC :: pA^c ++ [incc x]` (`Bw` is the
  `pD^c ++ [x] -> pA^c ++ [incc x]` part); `JbZC` and `JbZA` are
  `bor2_val`'s `z -> decz z` over the same `Bw`. `z` is `0` for the first
  three and `3` for the last two. `jb-hp` gives `b = b2 + 2` for the `Hp`
  values (at any accumulator), `jb-sd` gives `z + d = d2 + 1` for the
  `Sdw` sums, and `jb-nl` the frozen-free result and its length. The
  value change `k1` seems to need no lemma of its own here: it would
  follow from `tv-rel` on both words, and the `cellsW` change from
  `cw-nf`, as in `stepcore-t`.
- `jump-word` is the word part of `jump_core8` / `jump_coreZ`: for
  `W = w ++ [b]` with `w = u ++ M ++ v`, `|v| = p - 1`, and `Jb M M2 z`,
  it builds `W1 = u ++ M2 ++ v ++ [inc b]` (frozen-free, of the same
  length) with `h1 + 2 Q = h + bq` for the `Hp` values (`Q = 4^p`,
  `bz = 4 bq`, Rocq's `bD b`) and `D1 + bz = D + z + 2` for the `Sdw`
  sums (Rocq's `D' = Dnext b D (+ 3)`).
- `jump-sc` is `fastStepC_core` / `fastStepZ_core` from there: given
  `InvB`, the gap as in `Rsc` (`G + 2 = 2^(2p+3)`) and a canonicity
  proof `PBlk P r1 W1` (Rocq's `critb8` result), it gives
  `StepCore P rho G kr rho2 D1` with `3 kr + z = G` (so `kr = 2 L_p` or
  `2 L_p - 1`), the value change coming from `tv-rel` on both words and
  the cell relation from `inv-cb` and `cw-nf`.
- `fast-step8` is `fastStep8` without lin3s7's `fastStep` (that is
  `fastStepC`, else `fastStepZ`, with `fastStep8_core` built in): from
  `InvB P rho D b`, the level `p >= 1` and the gap as in `Rsc` (no
  `isP4`), it reads `h = (3 rho - D) / 4`, picks the block length from
  the digits of `h / 4^p` (uncertified: one pair for a digit `2` or `3`,
  else the zero digits above it plus two, as `borrowC` / `borrowZ`
  scan), decodes the block with `low-dec`, checks its shape with
  `jb-chk`, and then runs `jump-word`, `critb8` and `jump-sc`, giving
  `kr`, `rho2`, `D2` and the `StepCore`.
- In scratch tests (not committed), `critb8` agreed with a hand check
  of `okW` on seven words of two to six pairs, and `fast-step8` with a
  Python transcription of Rocq's `fastStepC` / `fastStepZ` on 80 random
  canonical blocks of three to seven pairs (64 steps, 16 refusals),
  under `comptime-match`.

- `step-w` is `stepW`'s machine run, stated over the CHAIN register of
  `cf-step` (`bb/l3c10-blklaw2.sl`) rather than over lin3d31's `stepb`,
  which has no counterpart here: from `Phi F s X (TtE)` of an `FE` or
  `FO` family at `Q` levels (`FQ F Q`), a `StepCore Q s G kr rho2 D2`, the
  right tape `0^G 1^6 y` read by `X` (`Xb X rc xr`) and the left tape
  `00 1^nn lz`, it gives the `Run` of `kr` rounds to `00 1^(nn + 3 kr) lz`
  and `Phi F2 rho2 X2 (TtE)` of the next family (`FNx F F2`, at `Q + 1`),
  with `X2` reading `y`. It needs no runtime check. The rounds are
  `phi-chain` / `rdk-run` (`rdk-of` also takes `kr = 0`); the zeros they
  use, `G - 2`, come from `rdk-cells` and StepCore's cell relation through
  `phi-cw2` (`dg-cw`: the cells of `Phi`'s tokens minus Rocq's `cellsW`
  depend only on the family and the length); the contact `00 1^6` is the
  tokens `Tp T1 T0` that the next family's encoding appends (`dg-ex3`,
  `enc-ap3`), as in `cf-step`. `blk-max` (`rho <= Top p` for a `PBlk`) and
  `blk-max-o` (the `FO` bound, from a top pair with high digit 0) stand
  for Rocq's `okW_blk` there.

- `low-dec` decodes bottom-up (`bdec`): two `bit-test`s per pair,
  carrying the split `LowH h (2j) H V` of `bb/l3phi.sl` (`bitat-h`,
  `lowh-top`, `lowh-small`), so it seems to cost a constant number of
  operations on small numbers per pair. Compiled, 200,000 pairs took
  about 2 s in a scratch test, most of it the test's own `p4-run`.
- `invb-word` is `InvB_word`: from `P`, `rho` and `D` with
  `InvB P rho D pDp` it computes `(3 rho - D) / 16` (the `Hp` value of the
  word above `pDp`), decodes it with `low-dec` into `P - 1` pairs, appends
  `pDp`, and returns the word with its `PBlk`. In a scratch test it gave
  back each of four words (zero to four pairs above `pDp`).

## The train check (`bb/l3c10-tlaw.sl`, step 3)

What follows seems to be lin3r14_win.v's `trainChk` and `trainChk_sound`,
with the soundness checked by elaboration: `train-chk` returns, on
success, the erased `Rsc` of the whole train, so no soundness lemma is
stated separately.

- `Wnd lo hi j h` is a window certificate at level `j` on the number `h`
  (Hp coordinates, that is Rocq's `Tv / 4`): the low `j` pairs of
  `h mod 4^j` decoded (`low-dec`), canonical (`okr`, a `PBlk`), the top
  one not `pA`, `j < lo` and `4 hi + 7 < 4^j`. `win-chk` makes one,
  `win-any` tries the levels `jl(hi) .. jl(hi) + 3` as `winAny` does.
- `win-blk` stands for `critb8_win` / `winAt_critb8`: from a `Wnd` on the
  value of a frozen-free word of length `n`, `lo <= n <= hi`, it gives the
  word's `PBlk` (as `critbh` does, with `sd-le4` for Rocq's
  `sD_NF_bnd`). It gives the canonicity directly, so Rocq's upper bound
  `4^j <= 256 (Dlo + 7)` and its `fastStep8_D` lower bound seem not to
  be needed and are left out.
- `scan-jb` is `scanCZ` over the word: when the part of the word above
  the jump level has value at least 2, one of `Jb`'s shapes is there.
  `fs8-some` is `fs8_some`: from `InvB`, the size bound and a `Wnd` on
  the jump value it gives a `StepCore`, without running `fast-step8`.
- `Trw` is a train's `Ttr` with a `Wnd` on each marker's jump value, and
  `fsrun-w` (`fsRun_regW`) turns it into the train's `Rsc`.
- `ttr-open` is the converse of `ttr-closed`: when the closed form of the
  train's last value is a natural number, `Ttr` holds (Rocq's
  `Uz_nonneg` with the check `UzC (M-1) >= 0`).
- `inv-step` carries the closed form `u_k + 2 4^(p_k + 2) S16(k) = 4^k H0`
  along a `Ttr` (Rocq's `Uz` / `SzC`); `s16-split`, `res-cong`,
  `wnd-mod` (`winOK_mod`), `far-zero` (`vwin_zero`) and `far-vw`
  (`Uz_far`, with Rocq's `vwin p J` as `2 4^p S16(J+1)` modulo `4^J`)
  move a window to a marker `k >= J`; `Vws` holds the windows on
  `vwin p` for `p` from `p0 - M + 1` up to `min(J, p0 - J + 1)` (or none),
  and `trw-far` builds the `Trw` of the markers from `J` on.
- `train-chk P rho D p M b` checks `1 <= M <= p`, the first marker's size
  bound `2^(2p+3) <= 3 rho - D`, the closed form (`ttr-open`), the windows
  of the first `min(M, J)` markers (`trw-near`, which computes their
  values one subtraction at a time along the certified `Ttr`, where Rocq
  evaluates `UzC k` for each `k`), and, when `M > J`, the zero window and
  the `vwin` windows (`far-run`, `vws-run`), with `J = jl(P + M) + 4`.

In a scratch test (not committed), over the 16,320 canonical words
`w ++ [pD]` of 8 pairs and every train with `1 <= M <= p <= 6`,
`train-chk` accepted exactly the trains on which a chain of `fast-step8`
succeeded (320,013 of 342,720). Over 2,988 sampled canonical words of 14
pairs and `1 <= M <= p <= 12` (so that the `M > J` part also runs),
225,319 trains were accepted by both and 7,158 by neither; 445 were
accepted by `fast-step8` only and 142 by `train-chk` only, all with
`M <= 7`, so in the first-`J` part. The first seem to be trains whose
windows would need a level below `jl(n)`, which Rocq's check refuses as
well (`trainChk` is sufficient, not necessary); the second seem to be
windows at a level `critb8` does not try, which the dropped upper bound
allows. No test has yet run on a train of the probe.

## The train step (`bb/l3c10-tlaw.sl`, step 4)

What follows seems to be lin3s11_train.v's `trainStep` with
`trainStep_chRun` and `trainStep_items`, its soundness checked by
elaboration. It is stated over `cf-one`'s CHAIN state rather than over
Rocq's `fstate`: `cx-train` reads lin3s7's `InvB` off the `Fs` of the
register (its `Fb` and the reversed word that `WrL` holds, whose head is
`b`), so Rocq's `FInv` seems not to be needed as a definition of its own.

- `trg-split` splits a `Trg` after `k` markers (Rocq's `regRuns_add`),
  and `rsc-run` folds `step-w` over a train's `Rsc` and the `Trg` of
  its markers: the run of `3 kr` ones on the left, the next family
  (`FNk`, `k` applications of `FNx`) and its `Phi` reading the rest.
- `sc-node` is one marker's `3 kq + D1 + bD b = (G + 2) + D`, from
  StepCore's cell relation, `inv-cb` and `cw-nf`; `rsc-kr` sums it over
  the train (`Gsm`, the sum of the `g_i + 2`), which seems to be Rocq's
  `gS2C p0 k + Dv - Dv' - bD b`. `gs-run` computes the sum with one
  `shl` and one addition per marker (Rocq has a closed form).
- `word-of-t` is `regStateF` / `sDT`: from the `T` after the train
  (`reg-t`) it decodes the word with `low-dec`, as `invb-word` does, and
  gives `D2` (`sd-run`) and `rho2 = (T + D2) / 3`. `fs-w` builds the next
  `Fs` from that word with `ana-tail`, so the register after the train is
  not rebuilt from `rho2` (lin3e47 notes that its fast block walk can
  fail on such words).
- `cx-train` takes `MkRg p M` at the head of the right runs, crosses
  `k = min(M - 1, p - 1)` markers when `train-chk` accepts, and leaves
  `MkRg (p - k) (M - k)`.

## The CHAIN over the train (`bb/l3c10-tlaw.sl`, step 5)

What follows seems to be lin3e47_chain.v's `sstepX`, `chainLoopSX` and
`try_chainX`, its soundness checked by elaboration.

- `cx-one` is `sstepX`: `cx-fold` folds `0^(g_(p+1)) 1^6` in front of
  `MkRg p M` into `MkRg (p + 1) (M + 1)` (Rocq's fold case), then
  `cx-train`; otherwise `cx-unf` makes the first four items explicit
  (as `unfold1` until `len4`), and `cf-one` takes the marker step
  (`cf-step`, for `b = pDp`) or the list step (`ms-loop`).
- `cf-loop-of` (`bb/l3c10-blklaw2.sl`) builds the CHAIN loop over a
  given step, at a level above the step's: `cf-loop` is it over
  `cf-one`, `cx-loop` over `cx-one`. `mac-chainx` is
  `mac-chain3g` over `cx-loop`, started from `cs-of` rather than from no
  CHAIN state. It is index 46 of `s15-ent`, tried before 40.
- Departures from Rocq, as far as this session can tell: the sum of the
  gaps is computed marker by marker, and `cf-one`'s list step is tried
  whenever its marker step fails, not only while there is no CHAIN
  state.

## Measurements

Shared 4-core container, single runs; the base is `86473f2b`. Runs
marked "with others" shared the machine with one to three other runs of
these checks.

| check | this code | base |
|---|---|---|
| `bb/l3c10bound.sl`, `--goal proved`, side by side, with others | PASS, 86.9 s user, 0.74 GB | PASS, 84.4 s user, 0.68 GB |
| `bb/l3c10bound-110012-bstr.sh` under `/usr/bin/time -v` | PASS, exit 0, 8:32 wall, 1,876 s user, 3.45 GB (alone) | PASS, exit 0, 10:06 wall, 1,880 s user, 3.45 GB (with others) |
| probe, 6,000 moves from `q10597`, alone | 672 s CPU in all, 492 s in the macros' tries, 0.50 GB | 1,367 s, 1,218 s, 0.50 GB (the run of the base's notes) |

- In the probe with this code: 5,384 M9 take 439 s (the base 1,171 s),
  198 of them over 1 s (261 s, the longest 1.66 s); 256 WALKN take
  38 s (34 s); 358 SWEEP3 take 14 s (12 s). The rest of the CPU, about
  30 ms a move, is the harness's own work between moves.

With `bb/l3c10-ctok.sl` and `bb/l3c10-tlaw.sl` in the goals' list and
index 46 in `s15-ent`: `bb/l3c10bound.sl` PASS, 102.7 s user, 0.79 GB,
side by side with `011f4a81` (100.1 s, 0.73 GB);
`bb/l3c10bound-110012-bstr.sh` PASS, exit 0, 9:02 wall, 1,984.5 s user,
3.45 GB, alone. The goals' inputs are unchanged, so these seem to be
noise around the figures above. The two files add shadowing warnings
of their own to the list's.

With `bb/l3c10-atrain.sl` in the goals' list and indices 43, 44, 45, 47
and 137 in `s15-lm`: `bb/l3c10bound.sl` PASS, 95.0 s user, 0.84 GB;
`bb/l3c10bound-110012-bstr.sh` PASS, exit 0, three runs alone: 9:37,
9:46 and 8:50 wall, 2,128, 2,147 and 1,945 s user, 3.45 GB. The base
`5738d0b0` once alone: 9:18 wall, 1,991 s user. The goals' inputs are
unchanged, so the spread seems to be noise.
