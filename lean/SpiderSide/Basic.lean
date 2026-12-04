/-
Side lemma of the Spider: the position in terms of the 17 lines around the Spider.
-/
import SpiderSide.Pick

namespace SpiderSide

/-- Line `i` relative to the Spider: (height relative to its ring, flag). -/
def rl (p : Pos) (i : ℤ) : Ln := ((p.line (p.w + i)).1 - p.R, (p.line (p.w + i)).2)

theorem run_window (p : Pos) :
    run p (p.w - 8) 17 p.R =
      [rl p (-8), rl p (-7), rl p (-6), rl p (-5), rl p (-4), rl p (-3), rl p (-2), rl p (-1), rl p 0,
       rl p 1, rl p 2, rl p 3, rl p 4, rl p 5, rl p 6, rl p 7, rl p 8] := by
  simp only [run, rl, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil]
  push_cast
  have e : ∀ k : ℤ, p.w - 8 + k = p.w + (k - 8) := fun k => by omega
  simp only [e]
  rfl

theorem lineAt_window (p : Pos) (i : ℤ) (h1 : -2 ≤ i) (h2 : i ≤ 2) :
    lineAt (run p (p.w - 8) 17 p.R) i = rl p i := by
  rw [run_window]
  rcases (show i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem visited_rl (p : Pos) (m : ℤ × ℤ) :
    visited (rl p m.2) m.1 = true ↔ Visited (p.line (p.w + m.2)) (p.R + m.1) := by
  rw [visited_iff]
  unfold Visited rl
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · left; simp only at h; omega
    · right; simp only at h1 h2; exact ⟨h1, by omega⟩
  · rintro (h | ⟨h1, h2⟩)
    · left; simp only; omega
    · right; simp only; exact ⟨h1, by omega⟩

open Classical in
theorem pick_iff (p : Pos) (m : ℤ × ℤ) :
    pick (run p (p.w - 8) 17 p.R) = some m ↔ Picks p m := by
  have hcongr : moveOrder.find? (fun m => !visited (lineAt (run p (p.w - 8) 17 p.R) m.2) m.1) =
      moveOrder.find? (fun x => decide (Free p x)) := by
    apply List.find?_congr
    intro x hx
    have hb : -2 ≤ x.2 ∧ x.2 ≤ 2 := by
      have : ∀ y ∈ moveOrder, -2 ≤ y.2 ∧ y.2 ≤ 2 := by decide
      exact this x hx
    rw [lineAt_window p x.2 hb.1 hb.2]
    have := visited_rl p x
    unfold Free
    by_cases hv : visited (rl p x.2) x.1 = true
    · simp [hv, this.1 hv]
    · have hv' : visited (rl p x.2) x.1 = false := by simpa using hv
      have : ¬ Visited (p.line (p.w + x.2)) (p.R + x.1) := fun h => hv (this.2 h)
      simp [hv', this]
  unfold pick
  rw [hcongr]
  exact find_iff_picks (Free p) m

theorem picks_unique {p : Pos} {m m' : ℤ × ℤ} (h : Picks p m) (h' : Picks p m') : m = m' := by
  have a := h.2.2 m' h'.1 h'.2.1
  have b := h'.2.2 m h.1 h.2.1
  ext <;> omega

theorem land_iff (p : Pos) (c o : ℤ) (nl : Ln) :
    land (rl p c) o = some nl ↔ Lands (p.line (p.w + c)) (p.R + o) (nl.1 + p.R, nl.2) := by
  obtain ⟨nh, ns⟩ := nl
  rcases hl : p.line (p.w + c) with ⟨H, s⟩
  cases s <;> cases ns <;> simp [land, Lands, rl, hl] <;> (try split_ifs) <;> (try simp) <;> omega

theorem lands_unique {l : Ln} {r : ℤ} {a b : Ln} (ha : Lands l r a) (hb : Lands l r b) : a = b := by
  unfold Lands at ha hb
  rcases ha with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;> rcases hb with ⟨h4, h5⟩ | ⟨h4, h5, h6⟩
  · rw [h2, h5]
  · omega
  · omega
  · rw [h3, h6]

/-- A run of 7 lines that does not contain the changed line is unchanged. -/
theorem run7_update (p : Pos) (x : ℤ) (l : Ln) (w' R' : ℤ) (a : ℤ) (h : a + 6 < x ∨ x < a) :
    run ⟨Function.update p.line x l, w', R'⟩ a 7 ((Function.update p.line x l) a).1 =
      run p a 7 (p.line a).1 := by
  unfold run
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.1 hi
  have h1 : a + (i : ℤ) ≠ x := by omega
  have h2 : a ≠ x := by omega
  simp only [Function.update_of_ne h1, Function.update_of_ne h2]

end SpiderSide
