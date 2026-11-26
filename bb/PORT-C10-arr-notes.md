# Notes on an array tape for M9

These notes are a session's account of an experiment; the measurements
are single machines' timings and may be wrong in places.

## What is built

- `bb/l3aq.sl` keeps a run list in two arrays used as a stack, one of
  bits and one of lengths (`St L`), with an erased relation `Lr` to the
  list `L` of `Rn` that `bb/rle.sl`'s `Rq` holds, top of the stack first.
  A push writes one bit and one length at the top index, growing both
  arrays by doubling and copying when they are full. A length below
  `u62-modulus` is written with `array-place-imm` when the word it
  overwrites is also below it, and with `array-place` otherwise. Reading
  goes through a cursor: a suffix `R` of `L` (`Sfx L R`) and its length,
  so a reader walks down the stack by index without changing it, and
  `st-cut` makes such a suffix the whole stack. `Aq e` pairs two stacks
  as the tape for the erased `Rq` `e`, so every proof about `e` applies
  unchanged.
- `bb/l3c10-arr.sl` ports every branch of `c-move9` to `Aq`: the single
  step, WIPE and CHAIN-W, the L-moment parse, JUMP, ROUND, SWEEP, WALK
  and SHIFT, and the register rebuild (`a-xg`). Each port follows its
  list original step for step, with the same erased proofs, and its type
  is the list macro's soundness statement over `Aq`. Readers that may
  still fail (the parse, SHIFT's `takep` and strip) only read through
  cursors, so a branch that gives up leaves the tape as it was; writes
  come after the last check. `a10run` iterates `a-move9`, as `c10run`
  iterates `c-move9`. Token lists (`X`, `Z`), `decode` and `phi-run`
  are unchanged and still lists.
- `bb/l3c10-arr-smoke.sl` is `bb/l3c10smoke.sl` over `a10run`; it
  passes under `--goal proved`.
- The files go in the file list as `bb/gvec.sl bb/l3aq.sl
  bb/l3c10-arr.sl`, after `bb/l3c10h.sl` and before
  `bb/l3c10-blklaw.sl`, whose own constructor `ZN` shadows the `Zeros`
  constructor these files use.

## Measurements

One shared 4-core container, OCaml 4.14, user time, two runs each. Base
is `smain` (`c10run`) at c75a1803; the array runs are `amain`
(`a10run`). Every output below equals base's, and base's equals Rocq's
`sim9` at 10^6 and 10^7 moves.

| what | 10^6 | 10^7 |
|---|---|---|
| base, lists | 0.32, 0.36 s | 11.76, 11.86 s |
| array tape | 0.42, 0.46 s | 12.21, 12.20 s |
| array tape, `array-place` only (no `-imm` writes) | 0.49, 0.45 s | 12.91, 12.78 s |
| array tape, `divmod` in place of `u62-divmod` in the parse | 0.44, 0.42 s | 12.82, 12.31 s |
| array tape, slc `--inline 200` | 0.41, 0.38 s | 11.63, 11.30 s |
| base, `OCAMLRUNPARAM=s=8M` | – | 11.47 s |
| array tape, `OCAMLRUNPARAM=s=8M` | – | 14.22 s |

Rocq's `sim9` takes about 1.53 s and 89.7 s (earlier notes).

A callgrind profile of 10^7 moves executes about the same number of
instructions either way (90.7·10^9 for base, 89.4·10^9 for the arrays),
but distributes them differently. The garbage collector falls from about
33% of base to about 8%, which suggests that promoting freshly built tape
cells was most of base's collection work. What it saves seems to go to
the array accesses themselves: `st-rd`, `st-push`, `place-k` and
`caml_modify` are together about 27%. Each push is a bounds test, a read
of the word it overwrites, two `nat-fits-u62` tests and two array
writes, each an FFI call, and each reconstruction of a `St` or `Aq`
cell stores its changed fields with the write barrier. The pushes number
about 1.5·10^8 over 10^7 moves, most of them from SWEEP's stack
(`a-stack`), SHIFT's `rapp` and `pushrun`.

## What was not tried

- A reusable scratch array for `decode`'s digits or the token lists:
  the token lists feed proven code (`phi-chk`, `cells`, `rd-run`, the
  sweep and walk lemmas), so arrays there would mean porting those too.
- Keeping huge lengths in a separate array so that every length write
  could skip the read of the old word, and `imm` stores for the stack
  height; both look like a few percent at most from the profile.
- The free run (`bb/l3c10-run.sl`): with M9 itself no faster, the
  non-M9 macros, which are list-based, would each need a list view of the
  whole tape or a port of their own.
