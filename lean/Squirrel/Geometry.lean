import SquirrelStatement
import Leaper.Main
import Falafel.Tactic

/-!
# The square outside, the entry square, and the one inequality

For a square p on ring r ≥ 1, `outer p` is the square 2 rings straight out (its inner square is
p), and `entry p` is the square 2 rings out and 2 squares counter-clockwise. Every square one
move away from `entry p` has a spiral number at least that of p (`entry_low`). This is the whole
geometric content of the proof.
-/
namespace Squirrel

open Falafel (spiral)
open Leaper (rg ps)

/-- The square 2 rings straight out. -/
def outer (p : ℤ × ℤ) : ℤ × ℤ :=
  let x := p.1
  let y := p.2
  let r := ring p
  if x = r ∧ y > -r then (x + 2, y)
  else if y = r then (x, y + 2)
  else if x = -r then (x - 2, y)
  else (x, y - 2)

/-- The square 2 rings out and 2 squares counter-clockwise. -/
def entry (p : ℤ × ℤ) : ℤ × ℤ :=
  let x := p.1
  let y := p.2
  let r := ring p
  if x = r ∧ y > -r then (x + 2, y + 2)
  else if y = r then (x - 2, y + 2)
  else if x = -r then (x - 2, y - 2)
  else (x + 2, y - 2)

theorem ring_eq (p : ℤ × ℤ) : ring p = rg p.1 p.2 := Leaper.max_eq_rg p.1 p.2

theorem mem_squirrel (d : ℤ × ℤ) :
    d ∈ squirrel ↔ (-2 ≤ d.1 ∧ d.1 ≤ 2 ∧ -2 ≤ d.2 ∧ d.2 ≤ 2) ∧
      (d.1 = 2 ∨ d.1 = -2 ∨ d.2 = 2 ∨ d.2 = -2) := by
  show max |d.1| |d.2| = 2 ↔ _
  rw [Falafel.ring_iff]
  omega

/-- Ring and position of p, by side. -/
theorem side_cases (x y : ℤ) (hp : 1 ≤ rg x y) :
    let r := rg x y
    (-r ≤ x ∧ x ≤ r ∧ -r ≤ y ∧ y ≤ r) ∧
    ((x = r ∧ y > -r ∧ ps x y = y + r) ∨
     (¬ (x = r ∧ y > -r) ∧ y = r ∧ ps x y = 3 * r - x) ∨
     (¬ (x = r ∧ y > -r) ∧ y ≠ r ∧ x = -r ∧ ps x y = 5 * r - y) ∨
     (¬ (x = r ∧ y > -r) ∧ y ≠ r ∧ x ≠ -r ∧ y = -r ∧ ps x y = 7 * r + x)) := by
  intro r
  have b := (Falafel.ring_iff x y _).mp (Leaper.max_eq_rg x y)
  unfold ps
  simp only [r] at *
  generalize rg x y = r at *
  split_omega

theorem entry_low (p : ℤ × ℤ) (hp : 1 ≤ ring p) (z : ℤ × ℤ) (hz : z - entry p ∈ squirrel) :
    spiral p ≤ spiral z := by
  obtain ⟨x, y⟩ := p
  obtain ⟨u, v⟩ := z
  rw [mem_squirrel] at hz
  rw [ring_eq] at hp
  simp only at hp
  have hs := side_cases x y hp
  simp only at hs
  have he : entry (x, y) = (if x = rg x y ∧ y > -rg x y then (x + 2, y + 2)
      else if y = rg x y then (x - 2, y + 2)
      else if x = -rg x y then (x - 2, y - 2)
      else (x + 2, y - 2)) := by
    simp only [entry, ring_eq]
  rw [he] at hz
  apply Leaper.spiral_le_of_key
  generalize hP : ps x y = P at *
  generalize hR : rg x y = r at *
  obtain ⟨hb, h1 | h2 | h3 | h4⟩ := hs
  · rw [if_pos ⟨h1.1, h1.2.1⟩] at hz
    simp only [Prod.fst_sub, Prod.snd_sub] at hz
    unfold ps rg; split_omega
  · rw [if_neg h2.1, if_pos h2.2.1] at hz
    simp only [Prod.fst_sub, Prod.snd_sub] at hz
    unfold ps rg; split_omega
  · rw [if_neg h3.1, if_neg h3.2.1, if_pos h3.2.2.1] at hz
    simp only [Prod.fst_sub, Prod.snd_sub] at hz
    unfold ps rg; split_omega
  · rw [if_neg h4.1, if_neg h4.2.1, if_neg h4.2.2.1] at hz
    simp only [Prod.fst_sub, Prod.snd_sub] at hz
    unfold ps rg; split_omega

/-- `outer` and `entry` side by side. -/
theorem outer_entry_cases (x y r : ℤ) (hr : rg x y = r) (hp : 1 ≤ r) :
    (-r ≤ x ∧ x ≤ r ∧ -r ≤ y ∧ y ≤ r) ∧
    ((x = r ∧ -r < y ∧ y ≤ r ∧ outer (x, y) = (x + 2, y) ∧ entry (x, y) = (x + 2, y + 2)) ∨
     (y = r ∧ -r ≤ x ∧ x < r ∧ outer (x, y) = (x, y + 2) ∧ entry (x, y) = (x - 2, y + 2)) ∨
     (x = -r ∧ -r ≤ y ∧ y < r ∧ outer (x, y) = (x - 2, y) ∧ entry (x, y) = (x - 2, y - 2)) ∨
     (y = -r ∧ -r < x ∧ x ≤ r ∧ outer (x, y) = (x, y - 2) ∧ entry (x, y) = (x + 2, y - 2))) := by
  have hs := side_cases x y (hr ▸ hp)
  simp only [hr] at hs
  simp only [outer, entry, ring_eq, hr]
  obtain ⟨hb, h1 | h2 | h3 | h4⟩ := hs
  · rw [if_pos ⟨h1.1, h1.2.1⟩, if_pos ⟨h1.1, h1.2.1⟩]
    exact ⟨hb, Or.inl ⟨h1.1, h1.2.1, hb.2.2.2, rfl, rfl⟩⟩
  · rw [if_neg h2.1, if_pos h2.2.1, if_neg h2.1, if_pos h2.2.1]
    exact ⟨hb, Or.inr (Or.inl ⟨h2.2.1, by omega, by omega, rfl, rfl⟩)⟩
  · rw [if_neg h3.1, if_neg h3.2.1, if_pos h3.2.2.1, if_neg h3.1, if_neg h3.2.1, if_pos h3.2.2.1]
    exact ⟨hb, Or.inr (Or.inr (Or.inl ⟨h3.2.2.1, by omega, by omega, rfl, rfl⟩))⟩
  · rw [if_neg h4.1, if_neg h4.2.1, if_neg h4.2.2.1, if_neg h4.1, if_neg h4.2.1, if_neg h4.2.2.1]
    exact ⟨hb, Or.inr (Or.inr (Or.inr ⟨h4.2.2.2.1, by omega, by omega, rfl, rfl⟩))⟩

/-- The four sides, with `outer` and `entry` written out. -/
theorem sides (p : ℤ × ℤ) (hp : 1 ≤ ring p) : ∃ x y r, p = (x, y) ∧ 1 ≤ r ∧
    (-r ≤ x ∧ x ≤ r ∧ -r ≤ y ∧ y ≤ r) ∧
    ((x = r ∧ -r < y ∧ y ≤ r ∧ outer (x, y) = (x + 2, y) ∧ entry (x, y) = (x + 2, y + 2)) ∨
     (y = r ∧ -r ≤ x ∧ x < r ∧ outer (x, y) = (x, y + 2) ∧ entry (x, y) = (x - 2, y + 2)) ∨
     (x = -r ∧ -r ≤ y ∧ y < r ∧ outer (x, y) = (x - 2, y) ∧ entry (x, y) = (x - 2, y - 2)) ∨
     (y = -r ∧ -r < x ∧ x ≤ r ∧ outer (x, y) = (x, y - 2) ∧ entry (x, y) = (x + 2, y - 2))) := by
  obtain ⟨x, y⟩ := p
  rw [ring_eq] at hp
  exact ⟨x, y, _, rfl, hp, outer_entry_cases x y _ rfl hp⟩

macro "side_tac" : tactic => `(tactic| (
  simp only [inner, ring_eq, clamp, Int.max_def, Int.min_def, mem_squirrel, Prod.fst_sub,
    Prod.snd_sub]
  try unfold rg
  split_cases
  all_goals (try simp only [Prod.mk.injEq, ne_eq, not_and, and_true, true_and] at *); omega))

theorem outer_mem (p : ℤ × ℤ) (hp : 1 ≤ ring p) : outer p - p ∈ squirrel := by
  obtain ⟨x, y, r, rfl, hr, hb, h | h | h | h⟩ := sides p hp <;> rw [h.2.2.2.1] <;> side_tac

theorem entry_mem (p : ℤ × ℤ) (hp : 1 ≤ ring p) : entry p - p ∈ squirrel := by
  obtain ⟨x, y, r, rfl, hr, hb, h | h | h | h⟩ := sides p hp <;> rw [h.2.2.2.2] <;> side_tac

theorem ring_outer (p : ℤ × ℤ) (hp : 1 ≤ ring p) : 3 ≤ ring (outer p) := by
  obtain ⟨x, y, r, rfl, hr, hb, h | h | h | h⟩ := sides p hp <;> rw [h.2.2.2.1] <;> side_tac

macro "inner_tac" : tactic => `(tactic| (
  simp only [inner, ring_eq, clamp, Int.max_def, Int.min_def]
  unfold rg
  split_cases
  all_goals (try simp only [Prod.mk.injEq, and_true, true_and] at *); omega))

theorem inner_right (y r : ℤ) (hp : 1 ≤ r) (h2 : -r < y) (h3 : y ≤ r) :
    inner (r + 2, y) = (r, y) := by inner_tac
theorem inner_top (x r : ℤ) (hp : 1 ≤ r) (h2 : -r ≤ x) (h3 : x < r) :
    inner (x, r + 2) = (x, r) := by inner_tac
theorem inner_left (y r : ℤ) (hp : 1 ≤ r) (h2 : -r ≤ y) (h3 : y < r) :
    inner (-r - 2, y) = (-r, y) := by inner_tac
theorem inner_bottom (x r : ℤ) (hp : 1 ≤ r) (h2 : -r < x) (h3 : x ≤ r) :
    inner (x, -r - 2) = (x, -r) := by inner_tac

theorem inner_outer (p : ℤ × ℤ) (hp : 1 ≤ ring p) : inner (outer p) = p := by
  obtain ⟨x, y, r, e, hr, -, h | h | h | h⟩ := sides p hp
  · obtain ⟨h1, h2, h3, ho, -⟩ := h
    rw [e, ho, h1, inner_right y r hr h2 h3]
  · obtain ⟨h1, h2, h3, ho, -⟩ := h
    rw [e, ho, h1, inner_top x r hr h2 h3]
  · obtain ⟨h1, h2, h3, ho, -⟩ := h
    rw [e, ho, h1, show -r - 2 = -r - 2 from rfl, inner_left y r hr h2 h3]
  · obtain ⟨h1, h2, h3, ho, -⟩ := h
    rw [e, ho, h1, inner_bottom x r hr h2 h3]

theorem entry_ne_outer (p : ℤ × ℤ) (hp : 1 ≤ ring p) : entry p ≠ outer p := by
  obtain ⟨x, y, r, rfl, hr, hb, h | h | h | h⟩ := sides p hp <;>
    rw [h.2.2.2.1, h.2.2.2.2] <;> simp only [ne_eq, Prod.mk.injEq] <;> omega

theorem outer_ne (p : ℤ × ℤ) (hp : 1 ≤ ring p) : outer p ≠ p := by
  obtain ⟨x, y, r, rfl, hr, hb, h | h | h | h⟩ := sides p hp <;>
    rw [h.2.2.2.1] <;> simp only [ne_eq, Prod.mk.injEq] <;> omega

theorem entry_ne (p : ℤ × ℤ) (hp : 1 ≤ ring p) : entry p ≠ p := by
  obtain ⟨x, y, r, rfl, hr, hb, h | h | h | h⟩ := sides p hp <;>
    rw [h.2.2.2.2] <;> simp only [ne_eq, Prod.mk.injEq] <;> omega

/-- A move goes both ways. -/
theorem squirrel_symm {p q : ℤ × ℤ} (h : q - p ∈ squirrel) : p - q ∈ squirrel := by
  rw [mem_squirrel] at *
  simp only [Prod.fst_sub, Prod.snd_sub] at *
  omega

/-- Only the origin is on ring 0. -/
theorem ring_pos (p : ℤ × ℤ) (h : p ≠ (0, 0)) : 1 ≤ ring p := by
  obtain ⟨x, y⟩ := p
  have := (Falafel.ring_iff x y (ring (x, y))).mp rfl
  have hne : ¬ (x = 0 ∧ y = 0) := fun ⟨a, b⟩ => h (by rw [a, b])
  omega

end Squirrel
