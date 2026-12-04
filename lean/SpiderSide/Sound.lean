/-
Side lemma of the Spider: the check is sound.
-/
import SpiderSide.Basic

namespace SpiderSide

theorem good_of_inW (hc : certOK () = true) {w : List Ln} (h : inW w = true) :
    ∃ ws, succs w = some ws ∧ ∀ x ∈ ws, inW x = true := by
  unfold inW inSet at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  unfold certOK certOKWith at hc
  simp only [Bool.and_eq_true, List.all_eq_true] at hc
  have hk := hc.2 (wkey w) (Std.HashSet.mem_toList.2 (Std.HashSet.mem_iff_contains.2 h1))
  unfold good at hk
  rw [h2] at hk
  cases hs : succs w with
  | none => rw [hs] at hk; simp at hk
  | some ws =>
    rw [hs] at hk
    simp only [List.all_eq_true] at hk
    exact ⟨ws, rfl, fun x hx => hk x hx⟩

theorem inS_mem (hd : dataOK () = true) {r : List Ln} (h : inS r = true) : r ∈ patterns := by
  unfold dataOK at hd
  simp only [Bool.and_eq_true, List.all_eq_true] at hd
  unfold inS at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  have := hd.1 (key r) (Std.HashSet.mem_toList.2 (Std.HashSet.mem_iff_contains.2 h1))
  rw [h2] at this
  simpa using this

theorem pat_facts (hd : dataOK () = true) {pt : List Ln} (h : pt ∈ patterns) :
    pt.length = 7 ∧ pt.getD 6 (0, false) ∈ idxR.getD (key (pt.take 6)) [] ∧
      (-(pt.getD 1 (0, false)).1, (pt.getD 0 (0, false)).2) ∈ idxL.getD (key (rel (pt.drop 1))) [] := by
  unfold dataOK at hd
  simp only [Bool.and_eq_true, List.all_eq_true] at hd
  have := hd.2 pt h
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem run7_eq (p : Pos) (a base : ℤ) :
    run p a 7 base =
      [((p.line a).1 - base, (p.line a).2), ((p.line (a + 1)).1 - base, (p.line (a + 1)).2),
       ((p.line (a + 2)).1 - base, (p.line (a + 2)).2), ((p.line (a + 3)).1 - base, (p.line (a + 3)).2),
       ((p.line (a + 4)).1 - base, (p.line (a + 4)).2), ((p.line (a + 5)).1 - base, (p.line (a + 5)).2),
       ((p.line (a + 6)).1 - base, (p.line (a + 6)).2)] := by
  simp [run, List.range_succ]

/-- The line after six consecutive lines is among the candidates the check tries. -/
theorem nextR_real (hd : dataOK () = true) (p : Pos) (b : ℤ)
    (hpat : run p (p.w + b) 7 (p.line (p.w + b)).1 ∈ patterns) :
    rl p (b + 6) ∈ nextR [rl p b, rl p (b + 1), rl p (b + 2), rl p (b + 3), rl p (b + 4), rl p (b + 5)] := by
  obtain ⟨-, hR, -⟩ := pat_facts hd hpat
  rw [run7_eq] at hR
  have e : rel [rl p b, rl p (b + 1), rl p (b + 2), rl p (b + 3), rl p (b + 4), rl p (b + 5)] =
      List.take 6 [((p.line (p.w + b)).1 - (p.line (p.w + b)).1, (p.line (p.w + b)).2),
        ((p.line (p.w + b + 1)).1 - (p.line (p.w + b)).1, (p.line (p.w + b + 1)).2),
        ((p.line (p.w + b + 2)).1 - (p.line (p.w + b)).1, (p.line (p.w + b + 2)).2),
        ((p.line (p.w + b + 3)).1 - (p.line (p.w + b)).1, (p.line (p.w + b + 3)).2),
        ((p.line (p.w + b + 4)).1 - (p.line (p.w + b)).1, (p.line (p.w + b + 4)).2),
        ((p.line (p.w + b + 5)).1 - (p.line (p.w + b)).1, (p.line (p.w + b + 5)).2),
        ((p.line (p.w + b + 6)).1 - (p.line (p.w + b)).1, (p.line (p.w + b + 6)).2)] := by
    simp [rel, rl, ← Int.add_assoc] <;> omega
  simp only [nextR, List.mem_map]
  refine ⟨((p.line (p.w + b + 6)).1 - (p.line (p.w + b)).1, (p.line (p.w + b + 6)).2), ?_, ?_⟩
  · rw [e]; exact hR
  · simp only [rl, ← Int.add_assoc, Prod.mk.injEq, and_true]; omega

/-- The line before six consecutive lines is among the candidates the check tries. -/
theorem nextL_real (hd : dataOK () = true) (p : Pos) (b : ℤ)
    (hpat : run p (p.w + b) 7 (p.line (p.w + b)).1 ∈ patterns) :
    rl p b ∈ nextL [rl p (b + 1), rl p (b + 2), rl p (b + 3), rl p (b + 4), rl p (b + 5), rl p (b + 6)] := by
  obtain ⟨-, -, hL⟩ := pat_facts hd hpat
  rw [run7_eq] at hL
  have e : rel [rl p (b + 1), rl p (b + 2), rl p (b + 3), rl p (b + 4), rl p (b + 5), rl p (b + 6)] =
      rel (List.drop 1 [((p.line (p.w + b)).1 - (p.line (p.w + b)).1, (p.line (p.w + b)).2),
        ((p.line (p.w + b + 1)).1 - (p.line (p.w + b)).1, (p.line (p.w + b + 1)).2),
        ((p.line (p.w + b + 2)).1 - (p.line (p.w + b)).1, (p.line (p.w + b + 2)).2),
        ((p.line (p.w + b + 3)).1 - (p.line (p.w + b)).1, (p.line (p.w + b + 3)).2),
        ((p.line (p.w + b + 4)).1 - (p.line (p.w + b)).1, (p.line (p.w + b + 4)).2),
        ((p.line (p.w + b + 5)).1 - (p.line (p.w + b)).1, (p.line (p.w + b + 5)).2),
        ((p.line (p.w + b + 6)).1 - (p.line (p.w + b)).1, (p.line (p.w + b + 6)).2)]) := by
    simp [rel, rl, ← Int.add_assoc] <;> omega
  simp only [nextL, List.mem_map]
  refine ⟨(-((p.line (p.w + b + 1)).1 - (p.line (p.w + b)).1), (p.line (p.w + b)).2), ?_, ?_⟩
  · rw [e]; exact hL
  · simp only [rl, ← Int.add_assoc, Prod.mk.injEq, and_true]; omega

end SpiderSide
