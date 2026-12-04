/-
Side lemma of the Spider: the move the rule picks is the first free one in `moveOrder`.
-/
import SpiderSideStatement
import Falafel.Tactic

namespace SpiderSide

theorem isMove_iff (m : ℤ × ℤ) : IsMove m ↔ m ∈ moveOrder := by
  constructor
  · intro h
    obtain ⟨a, b⟩ := m
    have ha : -2 ≤ a ∧ a ≤ 2 := by
      unfold IsMove at h; simp only at h; omega
    have hb : -2 ≤ b ∧ b ≤ 2 := by
      unfold IsMove at h; simp only at h; omega
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    rcases (show a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl | rfl | rfl <;>
      rcases (show b = -2 ∨ b = -1 ∨ b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl | rfl | rfl | rfl | rfl <;> first | (exfalso; revert h; unfold IsMove; decide) | decide
  · intro h
    have : ∀ m ∈ moveOrder, IsMove m := by unfold IsMove; decide
    exact this m h

/-- `a` is strictly preferred to `b`. -/
def Before (a b : ℤ × ℤ) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ b.2 < a.2)

theorem moveOrder_sorted : moveOrder.Pairwise Before := by unfold Before; decide

theorem visited_iff (l : Ln) (r : ℤ) : visited l r = true ↔ Visited l r := by
  unfold visited Visited
  simp [Bool.or_eq_true, Bool.and_eq_true]

/-- For a predicate on moves: the first free move in `moveOrder` is the one the rule picks. -/
theorem find_iff_picks (free : ℤ × ℤ → Prop) [DecidablePred free] (m : ℤ × ℤ) :
    moveOrder.find? (fun x => decide (free x)) = some m ↔
      (IsMove m ∧ free m ∧ ∀ m', IsMove m' → free m' → m.1 < m'.1 ∨ (m.1 = m'.1 ∧ m'.2 ≤ m.2)) := by
  constructor
  · intro h
    rw [List.find?_eq_some_iff_append] at h
    obtain ⟨hm, as, bs, hl, hbefore⟩ := h
    have hmem : m ∈ moveOrder := by rw [hl]; simp
    refine ⟨(isMove_iff m).2 hmem, by simpa using hm, ?_⟩
    intro m' hm' hfree
    have hm'mem := (isMove_iff m').1 hm'
    rw [hl] at hm'mem
    have hs := moveOrder_sorted
    rw [hl] at hs
    rcases List.mem_append.1 hm'mem with h1 | h1
    · have := hbefore m' h1
      simp [hfree] at this
    · rcases List.mem_cons.1 h1 with h2 | h2
      · subst h2; right; exact ⟨rfl, Int.le_refl _⟩
      · have hp := (List.pairwise_append.1 hs).2.1
        have := List.rel_of_pairwise_cons hp h2
        unfold Before at this
        rcases this with h3 | ⟨h3, h4⟩
        · left; exact h3
        · right; exact ⟨h3, Int.le_of_lt h4⟩
  · rintro ⟨hm, hfree, hbest⟩
    have hmem := (isMove_iff m).1 hm
    have hsome : (moveOrder.find? (fun x => decide (free x))).isSome := by
      rw [List.find?_isSome]; exact ⟨m, hmem, by simpa using hfree⟩
    obtain ⟨m0, hm0⟩ := Option.isSome_iff_exists.1 hsome
    rw [hm0]
    have h0 := hm0
    rw [List.find?_eq_some_iff_append] at h0
    obtain ⟨hm0free, as, bs, hl, hbefore⟩ := h0
    have hm0free' : free m0 := by simpa using hm0free
    have hm0mem : m0 ∈ moveOrder := by rw [hl]; simp
    -- m is not before m0 in the list, so m0 is m or m0 is strictly preferred; hbest excludes the latter
    have h1 := hbest m0 ((isMove_iff m0).2 hm0mem) hm0free'
    have hs := moveOrder_sorted
    rw [hl] at hs hmem
    rcases List.mem_append.1 hmem with h2 | h2
    · have := hbefore m h2
      simp [hfree] at this
    · rcases List.mem_cons.1 h2 with h3 | h3
      · rw [h3]
      · have hp := (List.pairwise_append.1 hs).2.1
        have := List.rel_of_pairwise_cons hp h3
        unfold Before at this
        exfalso
        rcases this with h4 | ⟨h4, h5⟩ <;> rcases h1 with h6 | ⟨h6, h7⟩ <;> omega

end SpiderSide
