# The side lemma of the Spider in Lean

The Spider is F+D+A+N (OEIS A396103). Whether it is ever trapped is open. This library proves one
piece of a possible proof: on a straight side of the spiral, away from the corners, a certain
invariant is kept by every step, and while it holds the Spider is not trapped. It does not prove
that the Spider is never trapped.

Lean v4.36.0 alone, in the same Lake project as the other proofs. Made 24 to 25 Nov 2026.

## Status of the statement

`SpiderSideStatement.lean` (63 lines, md5 `b2cb881c398ecbd733c925a27281e4b5`). Martin approved
this text on 4 Dec 2026; its header comment still calls it a draft of 24 Nov 2026. Nobody else has
reviewed it.

## What is proved

`SpiderSide.side_lemma : SideLemma` (`SpiderSide/Theorems.lean`). `SideLemma`: on a straight side,
from every position satisfying the invariant `Inv`, the Spider has a move, lands with a gap of 0
or 1, and `Inv` holds again. `Inv`: the 17 lines around the Spider are a window of the set built
from the seed, and every 7 consecutive lines 3 or more lines from the Spider, on one side of it,
form one of the 1,102 patterns. `SpiderSide.seed_inW`: the seed, a window of the real walk, is in
the set.

## How

- `SpiderCheck/Data.lean`: the 1,102 patterns (as numbers) and the seed, generated from
  `spider-proof/cert/patterns.txt` and `seed.txt` (the generating script is not included).
- `SpiderCheck/Check.lean` (compiled): the finite check. `certOK ()` builds the set of windows
  reachable from the seed (17,715,362) and checks every one; `dataOK ()` checks the pattern tables.
- `SpiderSide/Pick.lean`, `Basic.lean`, `Sound.lean`, `Main.lean`: `sideLemma_of`: if `certOK ()` and
  `dataOK ()` are true then `SideLemma`. Axioms: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`.
- `SpiderSide/Theorems.lean`: `certOK () = true` and `dataOK () = true` by `native_decide`.

`spider-proof/cert/certcheck.c` is an independent check of the same certificate in C; see the
README there.

## The hand lemma: a trap needs a jump of 2

`SpiderSide/Hand.lean`, about one column at a time, so independent of where the column lies:
`lands_iff` (a landing in the sense of `Lands` is possible exactly on an unvisited ring less than 2
above the lowest unvisited one), `lands_visited` and `form_step` (a column of the form keeps the form
under such a landing, with exactly the landed ring added), `two_out_free` (after a landing the ring 2
further out on the same column is unvisited), `not_trapped_after_step` (so after every step the move
(2, 0) is free). No computation; axioms `propext`, `Classical.choice`, `Quot.sound`.

## What is trusted

`side_lemma` depends on `propext`, `Classical.choice`, `Quot.sound` and two `native_decide` axioms,
one for each evaluated check. `native_decide` runs compiled code and trusts the Lean compiler; 118
million cases are out of reach for the kernel.

The window keys are two 64-bit numbers. Nothing is proved about that encoding: wherever a key is used,
the check also tests that it decodes back to the window, and the proof uses only that test. The function
that builds the set is a `partial def`, opaque to the kernel; the proof never looks inside it, it uses
only that every member of the result passed the check.

## Build

    lake build SpiderSide                      # about 5 min and 6 GB of memory
    lake build spidercheck && .lake/build/bin/spidercheck    # the check alone

`SpiderCheck` is built with `precompileModules`, so that `native_decide` runs compiled code.
In `Check.lean` the set is handed to `certOKWith` as an argument on purpose: written with a `let`, the
compiled code rebuilt the whole set for every window.

## Not covered

- That the Spider's real walk on the spiral, away from corners, follows this straight-side model.
- That the invariant holds for the whole frontier at some step (only the seed window is shown to be in
  the set).
- Corners.
