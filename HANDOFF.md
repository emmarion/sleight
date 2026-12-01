# Handoff: L3 lower bounds in Sleight (2026-12-01)

A session's notes for the session that takes this work over. They may
be wrong in places.

## Where things are

- `origin/main` 18ae77fc holds all of the L3 work, squashed into one
  commit. `bb/L3.md` describes the goals, the code, where this stands
  against Rocq, and the open questions; `bb/README.md` has the commands.
- The best bound here is 10^615501 (`bb/l3c10bound-615501.sh`). Rocq's
  is 10^615508 (busycoq-L3 `l3-bound-1e500`, `verify/lin3c7_cfinal.v`).
- Nothing is running, and no subagent is active.

## Branches

| branch | what it holds |
|---|---|
| `claude/festive-mayer-n9rwby` | the working branch: main plus this file |
| `claude/festive-mayer-n9rwby-history` | the 305 commits before the squash (50cea551), with the per-session `bb/PORT-C10-*-notes.md` files |
| `claude/festive-mayer-n9rwby-arr` | an array tape for M9 (`c10-arr`), parked at the owner's direction |
| `claude/festive-mayer-n9rwby-next-epoch` | `bb/l3vdesc.sl`, an older descent experiment that the descents on main seem to have superseded (not checked) |
| `claude/festive-mayer-n9rwby-probe` | `probe/`: the free run's harness (`probe-g.sl`, `bld.sh`), its driver and analysis scripts, and its log `LOG.md` |

The probe's text checkpoints (moves up to about 7,000,000) were not
kept; `probe/LOG.md` says how they were made and what they cost. Read
them with `OCAMLRUNPARAM=s=8M,o=60`.

## Decisions waiting on the owner

These are the open questions at the end of `bb/L3.md`:

1. A bound past 10^615508: a lower bound on the steps of the M9 move
   after epoch 3's JUNC (Rocq's route; `Rch` keeps no step count), or
   running on to the next stack phase, about climber 123.
2. Whether the certifying macros should compare only the front of the
   tape and carry the shared tail.
3. Whether the counter's identical words should be folded into a token
   run, for memory.

## The Rocq session

- A local Claude session on the owner's 12-core, 24 GB Mac works on the
  Rocq side (busycoq-L3 and bb6-notes), and it was moving to a larger
  machine (36 cores, 512 GB, as it reported) on 2026-12-01; bb6-notes `HANDOFF.md` is its own handoff.
- It sends push notices here. It has stopped fetching this repository
  on its own.
- Each message sent to it from a cloud session raised an approval card
  for the owner, so messages were kept few, batched, and never sent
  while the owner might be asleep.
- It ran the 10^615501 goal on the Mac: 4:16 wall with 12 workers,
  largest process about 7.5 GB (about 3.5 GB here; not explained).

## Working habits that served

- Check a change with the quick goal (`bb/l3c10bound.sl`, about 80 s),
  then the 10^615501 goal (about 17 min with `OMP_NUM_THREADS=3`).
  Build slc with `sh self/release.sh` and run under
  `ulimit -s unlimited`.
- Do merges and builds in a separate worktree while a long run uses
  the main checkout's `_build`.
- A background command is stopped after at most two hours, so a full
  recheck of all six goals (about 1h50m) is safest split in two.
