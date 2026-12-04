/-
The Spider: a trap needs a jump of 2.   25 Nov 2026.

A column is a line of squares running straight out; its squares are named by their ring, an integer.
`Visited l x` says ring `x` is visited when the column is described by `l = (h, s)`: every ring below `h`,
and ring `h + 1` if `s`. This file is about one column at a time, so it does not depend on where the
column lies on the board. It uses no computation and only the standard axioms.

* `lands_iff`: an unvisited ring can be landed on in the sense of `Lands` exactly if it is less than 2
  rings above the lowest unvisited ring. So `Lands` fails only for a jump of 2 or more.
* `form_step`: a column of that form, after a landing without a jump of 2, has that form again, with
  exactly the landed ring added.
* `two_out_free`: after a landing, the ring 2 further out on the same column is unvisited.
* `not_trapped_after_step`: so after every step the move (2, 0) is free: the Spider is not trapped.
-/
import SpiderSideStatement
import Falafel.Tactic

namespace SpiderSide

/-- The set `V` of visited rings of a column is the one described by `l`. -/
def HasForm (V : Set ℤ) (l : Ln) : Prop := ∀ x, x ∈ V ↔ Visited l x

/-- Landing in the sense of `Lands` is possible exactly on an unvisited ring less than 2 above the
lowest unvisited one. -/
theorem lands_iff (l : Ln) (r : ℤ) : (∃ l', Lands l r l') ↔ (¬ Visited l r ∧ r < l.1 + 2) := by
  unfold Lands Visited
  constructor
  · rintro ⟨l', ⟨h1, -⟩ | ⟨h1, h2, -⟩⟩
    · exact ⟨by rintro (h3 | ⟨-, h4⟩) <;> omega, by omega⟩
    · refine ⟨?_, by omega⟩
      rintro (h3 | ⟨h3, -⟩)
      · omega
      · rw [h2] at h3; exact absurd h3 (by decide)
  · rintro ⟨hnv, hlt⟩
    by_cases h1 : r = l.1
    · exact ⟨_, Or.inl ⟨h1, rfl⟩⟩
    · have h2 : r = l.1 + 1 := by
        have : ¬ r < l.1 := fun h => hnv (Or.inl h)
        omega
      have h3 : l.2 = false := by
        refine Classical.byContradiction fun hc => ?_
        exact hnv (Or.inr ⟨by simpa using hc, h2⟩)
      exact ⟨_, Or.inr ⟨h2, h3, rfl⟩⟩

/-- A landing adds exactly the landed ring. -/
theorem lands_visited {l l' : Ln} {r : ℤ} (h : Lands l r l') (x : ℤ) :
    Visited l' x ↔ Visited l x ∨ x = r := by
  obtain ⟨h0, s⟩ := l
  unfold Lands at h
  unfold Visited
  rcases h with ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩
  · cases s <;> simp at h1 ⊢ <;> omega
  · simp only at h2; subst h2; simp at h1 ⊢; omega

/-- A column of the form keeps the form under a landing without a jump of 2. -/
theorem form_step {V : Set ℤ} {l : Ln} {r : ℤ} (hV : HasForm V l) (hr : r ∉ V) (hgap : r < l.1 + 2) :
    ∃ l', Lands l r l' ∧ HasForm (insert r V) l' := by
  have hnv : ¬ Visited l r := fun h => hr ((hV r).2 h)
  obtain ⟨l', hl'⟩ := (lands_iff l r).2 ⟨hnv, hgap⟩
  refine ⟨l', hl', fun x => ?_⟩
  rw [lands_visited hl' x, Set.mem_insert_iff, hV x]
  exact Or.comm

/-- After a landing on ring `r`, ring `r + 2` of the same column is unvisited. -/
theorem two_out_free {l l' : Ln} {r : ℤ} (h : Lands l r l') : ¬ Visited l' (r + 2) := by
  obtain ⟨h0, s⟩ := l
  unfold Lands at h
  unfold Visited
  rcases h with ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩
  · cases s <;> simp at h1 ⊢ <;> omega
  · simp at h1 ⊢; omega

/-- After every step the move two rings straight out is free, so the Spider is not trapped. -/
theorem not_trapped_after_step {p q : Pos} (h : Step p q) : IsMove (2, 0) ∧ Free q (2, 0) := by
  refine ⟨by unfold IsMove; decide, ?_⟩
  obtain ⟨m, l', -, hL, rfl⟩ := h
  show ¬ Visited (Function.update p.line (p.w + m.2) l' (p.w + m.2 + 0)) (p.R + m.1 + 2)
  rw [Int.add_zero, Function.update_self]
  exact two_out_free hL

end SpiderSide
