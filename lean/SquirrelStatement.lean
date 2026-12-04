import TrapStatement

/-!
# The Squirrel (OEIS A399315): a trap needs an unrepaired event

The Squirrel moves to any of the 16 squares at Chebyshev distance exactly 2. Whether its walk
ends is open. This file states what is proved: a trap needs an earlier outer-before-inner event
that was not repaired. So the repair conjecture below would give that the walk never ends and
that no square is ever cut off. The conjecture itself is not proved.

The square spiral is `Falafel.spiral` of `Statement.lean`. A run of `L` moves is `Trap.IsRun` of
`TrapStatement.lean`, and an infinite run is `Straight.IsWalk` of `StraightStatement.lean`. The
rule decides every move, so there is only one run of each length (`Trap.RunsAgree`), and the
claims are about the one walk of A399315.

The proofs are in the folder `Squirrel`; `Squirrel/Theorems.lean` has the theorems.
-/
namespace Squirrel

open Falafel (spiral)
open Trap (IsRun)
open Straight (IsWalk)

/-- The Squirrel's 16 moves: Knight, Dabbaba and Alfil. -/
def squirrel : Set (ℤ × ℤ) := fun d => max |d.1| |d.2| = 2

/-- The ring of a square: ring r holds the squares with max(|x|, |y|) = r. -/
def ring (p : ℤ × ℤ) : ℤ := max |p.1| |p.2|

/-- `v` limited to the range from `lo` to `hi`. -/
def clamp (lo hi v : ℤ) : ℤ := max lo (min hi v)

/-- The inner square of a square on ring r ≥ 3: the square 2 rings further in, straight inward
from the side the square lies on. At the ends of a side it is moved along ring r - 2 to the
nearest square of the same side. The sides are those of the numbering: right x = r, -r < y ≤ r;
top y = r, -r ≤ x < r; left x = -r, -r ≤ y < r; bottom y = -r, -r < x ≤ r. -/
def inner (p : ℤ × ℤ) : ℤ × ℤ :=
  let x := p.1
  let y := p.2
  let r := ring p
  if x = r ∧ y > -r then (r - 2, clamp (-r + 3) (r - 2) y)    -- right side
  else if y = r then (clamp (-r + 2) (r - 3) x, r - 2)         -- top side
  else if x = -r then (-r + 2, clamp (-r + 2) (r - 3) y)       -- left side
  else (clamp (-r + 3) (r - 2) x, -r + 2)                      -- bottom side

/-- On ring 3: square 28 at (3, 0) has the inner square 2 at (1, 0); the corner square 31 at
(3, 3) has the inner square 3 at (1, 1); square 26 at (3, -2) has the inner square 2 as well. -/
example : spiral (3, 0) = 28 ∧ inner (3, 0) = (1, 0) ∧ spiral (3, 3) = 31 ∧ inner (3, 3) = (1, 1) ∧
    spiral (3, -2) = 26 ∧ inner (3, -2) = (1, 0) := by
  decide

/-- An outer-before-inner event at step `n`: the Squirrel lands on a square of ring 3 or more
whose inner square is not yet visited. It is repaired if the next move goes to that square. -/
def Event (a : ℕ → ℤ × ℤ) (n : ℕ) : Prop :=
  3 ≤ ring (a n) ∧ ∀ m ≤ n, a m ≠ inner (a n)

/-- The repair conjecture (open): every outer-before-inner event of the walk is repaired. -/
def RepairConjecture : Prop :=
  ∀ L (a : ℕ → ℤ × ℤ), IsRun squirrel L a → ∀ n < L, Event a n → a (n + 1) = inner (a n)

/-- A trap needs an unrepaired event. If the Squirrel is trapped after `L` moves, then at some
earlier step it landed on a square whose inner square is the trap square, while the trap square
was not yet visited, and it did not move there next. -/
def TrapNeedsUnrepairedEvent : Prop :=
  ∀ L (a : ℕ → ℤ × ℤ), IsRun squirrel L a → (∀ q, q - a L ∈ squirrel → ∃ m ≤ L, a m = q) →
    ∃ n < L, Event a n ∧ inner (a n) = a L ∧ a (n + 1) ≠ a L

/-- If the repair conjecture holds, the walk is never trapped: it has an infinite run. -/
def RepairGivesNeverTrapped : Prop :=
  RepairConjecture → ∃ a : ℕ → ℤ × ℤ, IsWalk squirrel a

/-- If the repair conjecture holds, no square is ever cut off: at every step, every square not
yet visited has a square one move away that is not yet visited either. -/
def RepairGivesNoSquareCutOff : Prop :=
  RepairConjecture → ∀ a : ℕ → ℤ × ℤ, IsWalk squirrel a →
    ∀ (u : ℤ × ℤ) (n : ℕ), (∀ m ≤ n, a m ≠ u) → ∃ q, q - u ∈ squirrel ∧ ∀ m ≤ n, a m ≠ q

end Squirrel
