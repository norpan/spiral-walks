import Squirrel.Geometry
import Trap.Main

/-!
# A trap needs an unrepaired event, and what the repair conjecture gives

Let the Squirrel be trapped on p after `L` moves. Every square one move away from p was visited
before. Two of them matter: `outer p`, 2 rings straight out, whose inner square is p, and
`entry p`, 2 rings out and 2 squares counter-clockwise.

- If the Squirrel came to p from `outer p`, look at `entry p`. It was visited at some earlier step
  and was not the last square before p, so the Squirrel moved on from it to a square with a lower
  number than p (p was then a move away and unvisited). But every square one move away from
  `entry p` has a number at least that of p (`entry_low`). Contradiction.
- So it came from elsewhere, and when it stood on `outer p` it did not move to p: an
  outer-before-inner event at `outer p` that was not repaired.
-/
namespace Squirrel

open Falafel (spiral)
open Trap (IsRun)
open Straight (IsWalk)

variable {L : ℕ} {a : ℕ → ℤ × ℤ}

/-- A square visited at step `m < L` and next to the unvisited square `q`: the next square has a
number at most that of `q`. -/
theorem next_le (ha : IsRun squirrel L a) {m : ℕ} (hm : m < L) {q : ℤ × ℤ}
    (hq : q - a m ∈ squirrel) (hfree : ∀ k ≤ m, a k ≠ q) : spiral (a (m + 1)) ≤ spiral q := by
  refine Int.not_lt.mp fun hlt => ?_
  obtain ⟨k, hk, e⟩ := ha.lowest m hm q hq hlt
  exact hfree k hk e

theorem trap_needs_unrepaired_event' : TrapNeedsUnrepairedEvent := by
  intro L a ha htrap
  have inj := ha.injective
  -- the trap square is not the origin
  have hp : 1 ≤ ring (a L) := by
    refine ring_pos _ fun h0 => ?_
    have hL : L = 0 := by
      have := inj 0 (Nat.zero_le _) L (Nat.le_refl _) (ha.start.trans h0.symm)
      omega
    obtain ⟨m, hm, e⟩ := htrap (2, 0) (by rw [h0, mem_squirrel]; simp only [Prod.fst_sub, Prod.snd_sub]; omega)
    have : m = 0 := by omega
    rw [this, ha.start] at e
    exact absurd e (by decide)
  -- the step at which the square outside was visited
  obtain ⟨m, hm, hmo⟩ := htrap (outer (a L)) (outer_mem _ hp)
  have hmL : m < L := by
    rcases Nat.lt_or_ge m L with h | h
    · exact h
    · exact absurd (by rw [show m = L by omega] at hmo; exact hmo.symm) (outer_ne _ hp)
  -- squares visited before step L are not the trap square
  have before : ∀ k < L, a k ≠ a L := fun k hk e => by
    have := inj k (by omega) L (Nat.le_refl _) e
    omega
  rcases Nat.lt_or_ge (m + 1) L with hlt | hge
  · -- came from elsewhere: the event at `outer p` was not repaired
    refine ⟨m, hmL, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hmo]; exact ring_outer _ hp
    · intro k hk e
      rw [hmo, inner_outer _ hp] at e
      exact before k (by omega) e
    · rw [hmo, inner_outer _ hp]
    · exact before (m + 1) hlt
  · -- came from `outer p`: impossible, look at `entry p`
    exfalso
    have hmL1 : m + 1 = L := by omega
    obtain ⟨k, hk, hke⟩ := htrap (entry (a L)) (entry_mem _ hp)
    have hkL : k + 1 < L := by
      rcases Nat.lt_or_ge (k + 1) L with h | h
      · exact h
      · rcases Nat.lt_or_ge k L with h' | h'
        · have : k = m := by omega
          rw [this, hmo] at hke
          exact (entry_ne_outer _ hp hke.symm).elim
        · rw [show k = L by omega] at hke
          exact (entry_ne _ hp hke.symm).elim
    -- from `entry p` the Squirrel moved to a square numbered at most p
    have h1 : spiral (a (k + 1)) ≤ spiral (a L) :=
      next_le ha (by omega) (by rw [hke]; exact squirrel_symm (entry_mem _ hp))
        (fun j hj => before j (by omega))
    -- every square one move from `entry p` is numbered at least p
    have h2 : spiral (a L) ≤ spiral (a (k + 1)) :=
      entry_low _ hp _ (by rw [← hke]; exact ha.move k (by omega))
    have e := Leaper.spiral_inj' _ _ (Int.le_antisymm h1 h2)
    exact before (k + 1) hkL e

/-- The squares one move away, as a list. -/
def moves : List (ℤ × ℤ) :=
  [(-2, -2), (-2, -1), (-2, 0), (-2, 1), (-2, 2), (-1, -2), (-1, 2), (0, -2), (0, 2), (1, -2),
   (1, 2), (2, -2), (2, -1), (2, 0), (2, 1), (2, 2)]

theorem mem_moves (d : ℤ × ℤ) : d ∈ squirrel ↔ d ∈ moves := by
  rw [mem_squirrel]
  obtain ⟨u, v⟩ := d
  simp only
  constructor
  · intro h
    have hu : u = -2 ∨ u = -1 ∨ u = 0 ∨ u = 1 ∨ u = 2 := by omega
    have hv : v = -2 ∨ v = -1 ∨ v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl <;>
      first | decide | (exfalso; omega)
  · intro h
    simp only [moves, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at h
    omega

/-- A nonempty list has an element with the least number. -/
theorem exists_min (l : List (ℤ × ℤ)) (h : l ≠ []) :
    ∃ q ∈ l, ∀ q' ∈ l, spiral q ≤ spiral q' := by
  induction l with
  | nil => exact absurd rfl h
  | cons c t ih =>
    by_cases ht : t = []
    · subst ht
      exact ⟨c, List.mem_cons_self, fun q' hq' => List.mem_singleton.mp hq' ▸ Int.le_refl _⟩
    · obtain ⟨q, hq, hmin⟩ := ih ht
      by_cases hc : spiral c ≤ spiral q
      · exact ⟨c, List.mem_cons_self, fun q' hq' => by
          rcases List.mem_cons.mp hq' with e | e
          · exact e ▸ Int.le_refl _
          · exact Int.le_trans hc (hmin q' e)⟩
      · exact ⟨q, List.mem_cons_of_mem _ hq, fun q' hq' => by
          rcases List.mem_cons.mp hq' with e | e
          · rw [e]; omega
          · exact hmin q' e⟩

/-- A run that is not trapped goes one move further. -/
theorem extend (ha : IsRun squirrel L a)
    (hfree : ∃ q, q - a L ∈ squirrel ∧ ∀ m ≤ L, a m ≠ q) :
    ∃ b : ℕ → ℤ × ℤ, IsRun squirrel (L + 1) b := by
  classical
  let cand := (moves.map (fun d => ((a L).1 + d.1, (a L).2 + d.2))).filter
    (fun q => decide (∀ m ≤ L, a m ≠ q))
  have mem_cand : ∀ q, q ∈ cand ↔ q - a L ∈ squirrel ∧ ∀ m ≤ L, a m ≠ q := by
    intro q
    simp only [cand, List.mem_filter, List.mem_map, decide_eq_true_eq, mem_moves]
    constructor
    · rintro ⟨⟨d, hd, rfl⟩, h⟩
      refine ⟨?_, h⟩
      have : ((a L).1 + d.1, (a L).2 + d.2) - a L = d := by
        obtain ⟨u, v⟩ := d
        show ((a L).1 + u - (a L).1, (a L).2 + v - (a L).2) = (u, v)
        simp only [Prod.mk.injEq]; omega
      rw [this]; exact hd
    · rintro ⟨hd, h⟩
      refine ⟨⟨q - a L, hd, ?_⟩, h⟩
      obtain ⟨x, y⟩ := q
      show ((a L).1 + (x - (a L).1), (a L).2 + (y - (a L).2)) = (x, y)
      simp only [Prod.mk.injEq]; omega
  obtain ⟨q0, hq0⟩ := hfree
  have hne : cand ≠ [] := fun h => by
    have := (mem_cand q0).mpr hq0
    rw [h] at this
    exact absurd this List.not_mem_nil
  obtain ⟨q, hq, hmin⟩ := exists_min cand hne
  obtain ⟨hqm, hqf⟩ := (mem_cand q).mp hq
  refine ⟨fun n => if n = L + 1 then q else a n, ⟨?_, ?_, ?_, ?_⟩⟩
  · show (if 0 = L + 1 then q else a 0) = (0, 0)
    rw [if_neg (by omega)]
    exact ha.start
  · intro m hm n hn e
    by_cases h1 : m = L + 1 <;> by_cases h2 : n = L + 1 <;> simp only [h1, h2, if_true, if_false] at e
    · omega
    · exact absurd e.symm (hqf n (by omega))
    · exact absurd e (hqf m (by omega))
    · exact ha.injective m (by omega) n (by omega) e
  · intro n hn
    by_cases h : n = L
    · subst h
      simp only [if_true, show ¬ n = n + 1 by omega, if_false]
      exact hqm
    · simp only [show ¬ n + 1 = L + 1 by omega, show ¬ n = L + 1 by omega, if_false]
      exact ha.move n (by omega)
  · intro n hn q' hq' hlt
    by_cases h : n = L
    · subst h
      simp only [show ¬ n = n + 1 by omega, if_false, if_true] at hq' hlt
      refine Classical.byContradiction fun hno => ?_
      have hfree' : ∀ m ≤ n, a m ≠ q' := fun m hm e =>
        hno ⟨m, by omega, by simp only [show ¬ m = n + 1 by omega, if_false]; exact e⟩
      have := hmin q' ((mem_cand q').mpr ⟨hq', hfree'⟩)
      omega
    · simp only [show ¬ n = L + 1 by omega, show ¬ n + 1 = L + 1 by omega, if_false] at hq' hlt
      obtain ⟨m, hm, e⟩ := ha.lowest n (by omega) q' hq' hlt
      exact ⟨m, hm, by simp only [show ¬ m = L + 1 by omega, if_false]; exact e⟩

/-- Under the repair conjecture there is a run of every length. -/
theorem runs_exist (hc : RepairConjecture) : ∀ L, ∃ a : ℕ → ℤ × ℤ, IsRun squirrel L a := by
  intro L
  induction L with
  | zero =>
    exact ⟨fun _ => (0, 0), rfl, fun m hm n hn _ => by omega,
      fun n hn => absurd hn (Nat.not_lt_zero _), fun n hn => absurd hn (Nat.not_lt_zero _)⟩
  | succ L ih =>
    obtain ⟨a, ha⟩ := ih
    refine extend ha (Classical.byContradiction fun hno => ?_)
    have htrap : ∀ q, q - a L ∈ squirrel → ∃ m ≤ L, a m = q := fun q hq =>
      Classical.byContradiction fun h => hno ⟨q, hq, fun m hm e => h ⟨m, hm, e⟩⟩
    obtain ⟨n, hn, hev, hin, hne⟩ := trap_needs_unrepaired_event' L a ha htrap
    exact hne ((hc L a ha n hn hev).trans hin)

theorem repair_gives_never_trapped' : RepairGivesNeverTrapped := by
  intro hc
  have hr := runs_exist hc
  let run : ℕ → ℕ → ℤ × ℤ := fun L => Classical.choose (hr L)
  have hrun : ∀ L, IsRun squirrel L (run L) := fun L => Classical.choose_spec (hr L)
  let w : ℕ → ℤ × ℤ := fun n => run n n
  -- w agrees with every run as far as that run goes
  have agree : ∀ N n, n ≤ N → w n = run N n := fun N n hn =>
    Trap.runs_agree' squirrel n _ _ (hrun n) ((hrun N).mono hn) n (Nat.le_refl _)
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · exact (hrun 0).start
  · intro m n e
    have := (hrun (max m n)).injective m (Nat.le_max_left _ _) n (Nat.le_max_right _ _)
    rw [← agree _ m (Nat.le_max_left _ _), ← agree _ n (Nat.le_max_right _ _)] at this
    exact this e
  · intro n
    rw [agree (n + 1) n (by omega), agree (n + 1) (n + 1) (Nat.le_refl _)]
    exact (hrun (n + 1)).move n (by omega)
  · intro n q hq hlt
    rw [agree (n + 1) n (by omega)] at hq
    rw [agree (n + 1) (n + 1) (Nat.le_refl _)] at hlt
    obtain ⟨m, hm, e⟩ := (hrun (n + 1)).lowest n (by omega) q hq hlt
    exact ⟨m, hm, (agree (n + 1) m (by omega)).trans e⟩

/-- The first `L` moves of an infinite run are a run. -/
theorem walk_run (ha : IsWalk squirrel a) (L : ℕ) : IsRun squirrel L a :=
  ⟨ha.start, fun m _ n _ e => ha.injective e, fun n _ => ha.move n,
   fun n _ => ha.lowest n⟩

theorem repair_gives_no_square_cut_off' : RepairGivesNoSquareCutOff := by
  intro hc a ha u n hu
  refine Classical.byContradiction fun hno => ?_
  have hall : ∀ q, q - u ∈ squirrel → ∃ m ≤ n, a m = q := fun q hq =>
    Classical.byContradiction fun h => hno ⟨q, hq, fun m hm e => h ⟨m, hm, e⟩⟩
  have hp : 1 ≤ ring u := ring_pos _ fun h0 => hu 0 (Nat.zero_le _) (ha.start.trans h0.symm)
  obtain ⟨m, hm, hmo⟩ := hall (outer u) (outer_mem _ hp)
  -- landing on `outer u` was an event, so the next square is u
  have hev : Event a m := ⟨by rw [hmo]; exact ring_outer _ hp, fun k hk e => by
    rw [hmo, inner_outer _ hp] at e; exact hu k (by omega) e⟩
  have hnext : a (m + 1) = u := by
    have := hc (m + 1) a (walk_run ha _) m (by omega) hev
    rw [this, hmo, inner_outer _ hp]
  have hmn : m = n := by
    rcases Nat.lt_or_ge m n with h | h
    · exact absurd hnext (hu (m + 1) (by omega))
    · omega
  subst hmn
  -- then the Squirrel is trapped on u after m + 1 moves
  obtain ⟨k, hk, hev', hin, hne⟩ := trap_needs_unrepaired_event' (m + 1) a (walk_run ha _)
    (fun q hq => by
      rw [hnext] at hq
      obtain ⟨j, hj, e⟩ := hall q hq
      exact ⟨j, by omega, e⟩)
  exact hne ((hc (m + 1) a (walk_run ha _) k hk hev').trans hin)

end Squirrel
