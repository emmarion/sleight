# `sorry`

This file records the owner's decisions on adding a Lean-like `sorry` to
Sleight, made in a chat discussion with a Claude session, and a plan for
implementing them. Nothing here is in DESIGN.md yet. Once the feature is
built, its DESIGN.md wording is settled with the owner under CLAUDE.md
rule 12, and this file shrinks to what is still open. Section references
are to DESIGN.md. Where this file argues that a rule is safe, the
argument is a session's reading, not checked by Lean or by a proof; part
13 lists what is unargued.

## Principles

1. **No `sorry`, no change.** A program without `sorry` means and checks
   exactly as it does without this feature.
2. **Checking does not look at taint.** A program is accepted or refused
   the same way whatever is tainted; taint governs only what runs and
   what is reported. The one exception is where elaboration needs a
   stored value that does not exist: head dispatch (item 7).
3. **Running never depends on a `sorry`.** Nothing that runs, at compile
   time or at run time, computes from a `sorry` or from facts forced by
   one. A tainted computation produces no value, never a different one,
   as a crash does (§31).
4. **Taint is decided from the text,** with no evaluation and no
   canonicalization.
5. **Goals do not trust taint.** A unit that contains a `sorry` proves
   nothing; taint's verdict is only a note (item 12).
6. **Goal modes certify; `sorry` is for development.** Only `--goal none`
   accepts a unit that contains a `sorry`.
7. **A `sorry` only withholds values.** What can be observed about an
   entry is what it would be if every gap were filled, except that a
   value that would have existed is missing.
8. **Results produced from a contradiction carry the contradiction's
   taint** (item 8).

A `sorry` is read as a **gap**: a placeholder for a form still to be
written, which inherits the obligations its context places on that form
(item 2).

## Design

1. **The form.** `(sorry e1 ... en)` is an expression whose size is its
   number of entries and which produces one new entry per entry. Each
   entry is written as a typed `let` binder is (§19), `(m T x)` or
   `(m e is x)`, with any multiplicity, and may add `at v` (§36). A
   `subterm` mark is refused. A `_` may stand for a type as §50 allows.
   `(sorry _)` takes the telescope its position expects, as `_` does
   in §47, including its `at` entries. The name is `sorry`.

2. **Gaps and their obligations.** A gap stands for one form, not for
   statements. The program is checked as if each gap met the
   obligations its context places on it, and its warning lists them
   (item 11). The obligations are those that a construct asserts of
   all its parts at once, which a completion's own checks would not
   catch:
   - **Erasing to nothing**, in an at-function body (§39) or an
     at-match branch (§40).
   - **`tail`**: code after a `tail` call must erase to nothing (§19).
   - **`delegate`**: a gap in argument position `i` of a `delegate`
     call must erase to a renaming of parameter `i` (§19).
   - **`unique` binders**: a gap may use each `unique` binder in scope
     only as the rest of its path leaves it (§15): once at `unique` if
     the path makes no other non-erased use, at `many` if the path uses
     it at `many`, and erased otherwise.
   - **Placement**: an entry written `at v`, or taken from an expected
     telescope with `at v`, is a gap for a value at `v`. It adds the
     slot fact the `at` return of a call adds (§36), and the target is
     a direct reference, not a use (§15).

   A completion that does not meet its obligations is an error at the
   completion.

3. **Taint.** Every entry may carry a taint mark:
   - every result of a `sorry` is tainted;
   - the result of an application, of a cell invocation, and of any
     special form is tainted when any argument is, at any
     multiplicity: erased arguments, the proofs of `(predates p)` and
     `(subterm p)`, and the proof of a `coerce` included;
   - every result of a call is tainted when the callee or any argument
     is;
   - a result of a `values` or of a body's final expression is tainted
     when the matching entry is;
   - a result of a `match` or `cell-match` is tainted when the
     scrutinee is, or the matching result of any branch is;
   - a `let` binder is tainted when the result it binds is, and so is
     every use of it;
   - `(slot-of x)` is tainted when `x` is;
   - a `_` is tainted when the term it is solved to mentions a tainted
     entry;
   - a result is tainted when a type written for it mentions a tainted
     entry: a function's or constructor's signature, its level
     included, the annotation of a `match`, `cell-match` or
     `open-absurd`, and a binder's type. A mention is a direct
     reference, a solved `_`, or a fetch form (§53) naming the entry,
     as written, without canonicalizing;
   - a `def-fns` or `def-unique` function is tainted when its
     signature mentions a tainted entry or any result of its body is
     tainted; within a block every function starts untainted, and
     taint spreads until nothing more becomes tainted;
   - a `def-adts` type constructor or value constructor is tainted when
     its signature mentions a tainted entry, and so is its
     `Matchable`;
   - items 6 and 8 give the remaining rules;
   - nothing else is tainted.

   So no untainted entry has a type that mentions a tainted entry.

4. **The `Sorry` state.** Entries have three states: `Settled`, `Sorry`,
   and `Hypothetical` (§5). An entry is `Sorry` when it is tainted and
   would otherwise be `Settled` (§29); a tainted entry that would
   otherwise be `Hypothetical` stays `Hypothetical`, with its mark. A
   `Sorry` entry has a minted type and a minted `is`, recorded as at
   site 1 of §29, and no stored value. A forwarding `let` (§19) passes
   `Sorry` on as it passes `Settled` on, inside a body too, and a
   `unique` binder of a `Sorry` entry is minted afresh as `Sorry` where
   one of a `Settled` entry is minted afresh as `Settled`. A tainted
   form in run position does not run, and its entries are `Sorry`; a
   function whose block ends tainted is `Sorry` after the block.

   `Resolution` (§65) gains `RSorry`, with no fields. `resolve` answers
   `RSorry` exactly where it would otherwise answer `RSettled`.

5. **Stripping.** Before code runs, every expression whose results are
   all tainted is removed, with everything in it, as erased positions
   are stripped. A match only some of whose results are tainted still
   runs, with the tainted entries of each branch's `values` stripped as
   erased entries are; a tainted `let` binder is stripped as an erased
   one is. Taint stays a mark of its own: it does not change any
   position's multiplicity, and the checks of §14 and §15 are made
   before stripping, ignoring taint.

6. **Statements that export facts.** A `let-match`, `comptime-match`,
   `open-adt`, `open-at-fn`, `slot-self`, or `slot-tag` whose subject is
   tainted taints:
   - inside a function body or match branch, every result of the
     innermost enclosing one, which then bubbles up by item 3;
   - in run position (§27), a `let`'s right-hand side there included,
     everything after it in the unit, across later files. The first
     such statement of a unit is its **tainted point**. After it,
     nothing runs, every entry made is `Sorry`, and every result is
     tainted.

   Wherever DESIGN.md reads "the facts of the innermost enclosing run
   position" (§4, §6, §7, §19, §29, §65), it means those facts as they
   stood before the tainted point. A plain tainted `let` does not set
   the tainted point: its facts are about its own new entries.

7. **Reading a stored value.** The one hard error is head dispatch
   (§6, §19) on a `Sorry` entry whose minted type canonicalizes to
   `(Special)` or `(Macro)`; this includes a macro defined after the
   tainted point. Every other reader goes on:
   - `comptime-match` binds its fields as `Sorry`, keeps its facts and
     sets the tainted point (item 6);
   - `prove-literal-lt` (§45), `unary` (§49), and `native-compute` (§72)
     give tainted results and evaluate nothing;
   - `compile-error` and `compile-warn` (§4) still fire, with a note
     that their message is tainted in place of its text;
   - `settled-of` (§64) accepts a `Sorry` entry, using its minted type
     and minted `is`, and gives a tainted handle.

   So every untainted handle denotes an untainted `Settled` entry.

8. **Contradictions.** Results produced from a contradiction rather than
   computed carry the taint of every entry the refuting part mentions:
   - an absurd-by-proof branch (§21) whose body mentions a tainted
     entry taints the results of its match;
   - the body of an `absurd` function (§25) that mentions a tainted
     entry taints the function;
   - an `open-absurd` used as an expression (§8) taints its own results
     when its argument is tainted, and nothing more. This rests on an
     invariant later changes must keep: no check is relaxed because an
     `open-absurd` is used as an expression. As a refutation in an
     absurd body (§51) it is part of that body.

9. **Capabilities.** DESIGN.md's claims that only one construct creates
   a value of some type read "only X creates an untainted Y": a
   `Matchable` (§8), a `World` (§42), a `MacroWorld` and a `Gensym`
   witness (§65), a handle (§64), an `AtFn` proof (§39), and a
   `Delegate` proof (§33). `sorry` may produce any of them; items 3, 5,
   and 6 keep a tainted one from having an effect.

10. **The driver and extern models.**
    - A tainted final value that would be printed (§27) prints as
      `sorry`. A tainted `Program`, or a tainted `Fn` the driver would
      apply, is an error at the final expression.
    - A `sorry` in the model body of an `extern` function (§42) taints
      the function, as in any body.

11. **Warnings.** Each `sorry` warns, with the telescope it stands for
    and the obligations of item 2 that apply to it. `;! suppress` does
    not silence the warning, so `--warnings-as-errors` fails a unit
    that contains a `sorry`. `dump-context` shows each entry's state.

12. **Goals.** Under `--goal open` and `--goal proved` (§71), a unit
    that contains a `sorry` anywhere fails: in erased code, in code
    never called, after the `qed`, or produced by a macro, as `goal`
    and `qed` are counted. The failure carries a note giving taint's
    verdict: whether the goal's type and, under `proved`, the `qed`'s
    result are untainted, and otherwise the `sorry`s they depend on.
    Under `--goal none` a `qed` in such a unit is checked and runs as
    before, and warns with the same note.

## Open questions

13. **Soundness.** Deferred by the owner. The intended shape is a
    SOUNDNESS.md part modelled on Pledge's part 12 (junk values, a
    weakened satisfaction relation, and a lemma per taint rule),
    covering the three states, the tainted point, items 6, 8, and 9,
    the obligations of item 2, and stripping as erasure, with `lean/`
    later. Whether it comes before, beside, or after implementation is
    undecided.
14. **An empty telescope.** Whether `(sorry)`, of size zero, is allowed.
15. **Multiplicity and position.** How the multiplicities written in a
    `sorry`'s telescope must relate to the position of the form (§14).
16. **`sorry` in a type.** Whether `sorry` may stand in a type or `is`
    expression, whose grammar (§9) admits no call.
17. **A `let-match` refuting with a tainted proof.** How a `let-match`
    whose absurd-by-proof branches (§52) mention a tainted entry is
    tainted, given that it has no results of its own.
18. **`open-adt` on a tainted `Matchable`.** Whether its distinctness
    check (§8) is still made from the `Matchable`'s type.

## Plan

Each stage lands in both implementations, the reference in `lib/` and
slc in `self/`, with `; warns:` and `; error:` tests run both ways under
`dune test`, and is timed slc on slc before it leaves the working branch
(CLAUDE.md rule 17).

1. **The form.** `sorry` as a special form (§54); its telescope,
   `(sorry _)`, and `at`; its results as fresh entries; the warning
   (item 11), documented in WARNINGS.md.
2. **Taint.** The mark on entries and the rules of item 3, the block
   fixed point included; `dump-context` shows it.
3. **States.** `Sorry`, `RSorry` in the prelude's `Resolution`, the
   readers of item 7, and `settled-of`.
4. **Statements and the tainted point.** Item 6, with the facts
   dispatch and the macro world read fixed at the tainted point.
5. **Stripping.** Item 5 in the evaluator and in extraction; run
   position not running tainted forms; the driver of item 10.
6. **Contradictions.** Item 8.
7. **Gap obligations.** Item 2 in the at-function, at-match, `tail`,
   `delegate`, `unique`, and `at` checks.
8. **Goals.** Item 12 and its notes; MANUAL.md.
9. **Documentation.** DESIGN.md under rule 12, EXAMPLES.md for the new
   tests, and this file reduced to what is still open.

Tests to write, at the stage named: a `sorry` at each multiplicity and
with `at` (1); taint through erased arguments, decrease proofs,
`coerce`, closures, signatures and annotations, and a block fixed point
(2); `resolve` answering `RSorry`, `settled-of` on a `Sorry` entry, and
dispatch on a tainted macro refused (3); a top-level `let-match`,
`comptime-match`, `open-at-fn`, and `slot-tag` on a tainted subject, a
macro defined before the tainted point still expanding after it, and one
defined after it refused (4); a match with mixed results running for its
untainted ones, a tainted `world-do` not performed, and a tainted final
value (5); an absurd branch, an `absurd` function, and an `open-absurd`
on a `sorry`'d `Matchable` (6); each obligation met and broken by a
completion (7); `--goal open` and `--goal proved` failing with each
note, and `--goal none` warning (8).
