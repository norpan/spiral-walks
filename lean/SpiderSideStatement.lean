/-
The side lemma of the Spider (N+D+F+A, OEIS A396103), on a straight side.  DRAFT of 24 Nov 2026.

Model. Lines are numbered by integers along the side, clockwise positive. Rings are integers, outward
positive. A line is (h, s): the rings below h are visited, ring h is not, ring h+1 is visited iff s,
and no ring above that is visited. The Spider stands on line w at ring R.

The certificate is in `SpiderCheck/Data.lean` (1,102 patterns and one window) and the finite check in
`SpiderCheck/Check.lean` (`certOK`). `certOK` is evaluated with `native_decide`, which trusts the Lean
compiler: 118 million cases are out of reach for the kernel.
-/
import Basic
import SpiderCheck.Check

namespace SpiderSide

/-- A position: all lines of the side, and the Spider's line and ring. -/
structure Pos where
  line : ℤ → Ln
  w : ℤ
  R : ℤ

/-- Ring `r` of line `l` is visited. -/
def Visited (l : Ln) (r : ℤ) : Prop := r < l.1 ∨ (l.2 = true ∧ r = l.1 + 1)

/-- The 20 moves as (rings out, lines clockwise): Chebyshev distance 2, or one step diagonally. -/
def IsMove (m : ℤ × ℤ) : Prop :=
  max m.1.natAbs m.2.natAbs = 2 ∨ (m.1.natAbs = 1 ∧ m.2.natAbs = 1)

/-- The square reached by move `m` is unvisited. -/
def Free (p : Pos) (m : ℤ × ℤ) : Prop := ¬ Visited (p.line (p.w + m.2)) (p.R + m.1)

/-- `m` is the move the rule picks: free, on the lowest ring, and among those the most clockwise.
On a straight side that is the lowest-numbered free square. -/
def Picks (p : Pos) (m : ℤ × ℤ) : Prop :=
  IsMove m ∧ Free p m ∧ ∀ m', IsMove m' → Free p m' → m.1 < m'.1 ∨ (m.1 = m'.1 ∧ m'.2 ≤ m.2)

/-- Landing on ring `r` of line `l` gives `l'`. Possible only with a gap of 0 or 1. -/
def Lands (l : Ln) (r : ℤ) (l' : Ln) : Prop :=
  (r = l.1 ∧ l' = (if l.2 then l.1 + 2 else l.1 + 1, false)) ∨ (r = l.1 + 1 ∧ l.2 = false ∧ l' = (l.1, true))

/-- One step of the walk. It exists only if the Spider is not trapped and lands with gap 0 or 1. -/
def Step (p q : Pos) : Prop :=
  ∃ m l', Picks p m ∧ Lands (p.line (p.w + m.2)) (p.R + m.1) l' ∧
    q = ⟨Function.update p.line (p.w + m.2) l', p.w + m.2, p.R + m.1⟩

/-- The lines `a, a+1, ..., a+n-1`, heights relative to `base`. -/
def run (p : Pos) (a : ℤ) (n : ℕ) (base : ℤ) : List Ln :=
  (List.range n).map fun (i : ℕ) => ((p.line (a + (i : ℤ))).1 - base, (p.line (a + (i : ℤ))).2)

/-- The invariant: the 17 lines around the Spider are a window of the set built from the seed, and
every 7 consecutive lines that all lie 3 or more lines from the Spider, on one side of it, form one
of the 1,102 patterns. -/
def Inv (p : Pos) : Prop :=
  inW (run p (p.w - 8) 17 p.R) = true ∧
    ∀ a : ℤ, (a + 6 ≤ p.w - 3 ∨ p.w + 3 ≤ a) → run p a 7 (p.line a).1 ∈ patterns

/-- The side lemma: from a position satisfying the invariant the Spider can move, lands with a gap
of 0 or 1, and the invariant holds again. -/
def SideLemma : Prop :=
  ∀ p : Pos, Inv p → (∃ q, Step p q) ∧ ∀ q, Step p q → Inv q

end SpiderSide
