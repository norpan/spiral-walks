# Side lemma of the Spider as a certificate

Made 24 Nov 2026. Straight side only; corners are not covered. The Lean proof built on this
certificate is in `lean/SpiderSide/`.

## The certificate

- `patterns.txt`: 1,102 patterns of 7 consecutive lines, "h,s" per line (h relative to the first line,
  s = 1 if the ring above the lowest unvisited one is visited). 47 have a flag. md5
  `6289793f41cb241466dc0b1dafb82992`. It is the output of a closure search, not included here.
- `seed.txt`: one window of 17 lines around the Spider (lines -8..8, h relative to the Spider's ring),
  a position of the real walk. md5 `6290ad051e7bc5d2887c2acda0ceed48`.

## The statement it certifies

Invariant: the 17 lines around the Spider form a window of W, and every 7 consecutive lines that all
lie 3 or more lines from the Spider, on one side of it, form one of the patterns. W is the set of
windows reachable from the seed under the check below (17,715,362 windows).

Checked: from every window of W, with every way of filling in the further lines that the patterns
allow, the Spider is not trapped, lands with a gap of 0 or 1, and the invariant holds again.

## The check

`certcheck.c` (md5 `3afa9da10a31d7537d1ebeab38cf87a6`; model and rules in its header comment) shares no
code with the search that produced the patterns.

    cc -O2 -o certcheck certcheck.c
    ./certcheck patterns.txt seed.txt seed

Output on 24 Nov 2026: windows built and checked 17,715,362, cases 117,843,251, CERTIFICATE ACCEPTED.
It rejects the certificate when the windows are cut down to 15, 13, 11, 9, 7 or 5 lines: the 17 lines
are needed in this form. In all these windows the Spider has at least 6 free moves.

## Not covered

- That the real walk on the spiral, away from corners, follows this model.
- The base case: that the invariant holds for the whole frontier at some step.
- Corners.
- The programs and the Lean proof were written by Claude; no person has reviewed them.
