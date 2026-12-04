/-
Side lemma of the Spider: the theorem, given that the two finite checks evaluate to true.
-/
import SpiderSide.Sound

namespace SpiderSide

/-- The 17 lines around the Spider after the move, in terms of the lines before it. -/
theorem run_new (p : Pos) (c o : ℤ) (nl : Ln) :
    run ⟨Function.update p.line (p.w + c) (nl.1 + p.R, nl.2), p.w + c, p.R + o⟩ (p.w + c - 8) 17 (p.R + o) =
      shift o [rl p (c - 8), rl p (c - 7), rl p (c - 6), rl p (c - 5), rl p (c - 4), rl p (c - 3), rl p (c - 2),
        rl p (c - 1), nl, rl p (c + 1), rl p (c + 2), rl p (c + 3), rl p (c + 4), rl p (c + 5), rl p (c + 6),
        rl p (c + 7), rl p (c + 8)] := by
  simp only [run, rl, shift, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, Function.update_apply]
  push_cast
  simp only [List.cons.injEq, Prod.mk.injEq, and_true]
  grind

/-- Seven consecutive lines, relative to the first, as a run of the position. -/
theorem rel7 (p : Pos) (b : ℤ) :
    rel [rl p b, rl p (b + 1), rl p (b + 2), rl p (b + 3), rl p (b + 4), rl p (b + 5), rl p (b + 6)] =
      run p (p.w + b) 7 (p.line (p.w + b)).1 := by
  rw [run7_eq]
  simp [rel, rl, ← Int.add_assoc] <;> omega

/-- The static part of the invariant after the move, given the runs that have become static. -/
theorem static_new (p : Pos) (c o : ℤ) (nl : Ln) (hc1 : -2 ≤ c) (hc2 : c ≤ 2)
    (hS : ∀ a : ℤ, (a + 6 ≤ p.w - 3 ∨ p.w + 3 ≤ a) → run p a 7 (p.line a).1 ∈ patterns)
    (hnew : ∀ a : ℤ, (a + 6 ≤ p.w + c - 3 ∨ p.w + c + 3 ≤ a) → ¬ (a + 6 ≤ p.w - 3 ∨ p.w + 3 ≤ a) →
      run p a 7 (p.line a).1 ∈ patterns) :
    ∀ a : ℤ, (a + 6 ≤ p.w + c - 3 ∨ p.w + c + 3 ≤ a) →
      run ⟨Function.update p.line (p.w + c) (nl.1 + p.R, nl.2), p.w + c, p.R + o⟩ a 7
        ((Function.update p.line (p.w + c) (nl.1 + p.R, nl.2)) a).1 ∈ patterns := by
  intro a ha
  rw [run7_update p (p.w + c) _ _ _ a (by omega)]
  by_cases hold : a + 6 ≤ p.w - 3 ∨ p.w + 3 ≤ a
  · exact hS a hold
  · exact hnew a ha hold

set_option maxRecDepth 100000 in
theorem inv_step (hc : certOK () = true) (hd : dataOK () = true) (p : Pos) (hW : inW (run p (p.w - 8) 17 p.R) = true)
    (hS : ∀ a : ℤ, (a + 6 ≤ p.w - 3 ∨ p.w + 3 ≤ a) → run p a 7 (p.line a).1 ∈ patterns)
    (o c : ℤ) (nl : Ln) (hcb : -2 ≤ c ∧ c ≤ 2)
    (ws : List (List Ln))
    (hsucc : (let v' := (run p (p.w - 8) 17 p.R).set (c + 8).toNat nl
      if c == 0 then some [shift o v']
      else if c == 1 then
        if inS (rel (v'.take 7)) then
          some ((nextR (v'.drop 11)).map fun l9 => shift o (v'.drop 1 ++ [l9]))
        else none
      else if c == 2 then
        if inS (rel (v'.take 7)) && inS (rel ((v'.drop 1).take 7)) then
          some ((nextR (v'.drop 11)).flatMap fun l9 =>
            (nextR (v'.drop 12 ++ [l9])).map fun l10 => shift o (v'.drop 2 ++ [l9, l10]))
        else none
      else if c == -1 then
        if inS (rel (v'.drop 10)) then
          some ((nextL (v'.take 6)).map fun l9 => shift o (l9 :: v'.take 16))
        else none
      else
        if inS (rel (v'.drop 10)) && inS (rel ((v'.drop 9).take 7)) then
          some ((nextL (v'.take 6)).flatMap fun l9 =>
            (nextL (l9 :: v'.take 5)).map fun l10 => shift o (l10 :: l9 :: v'.take 15))
        else none) = some ws)
    (hws : ∀ x ∈ ws, inW x = true) :
    Inv ⟨Function.update p.line (p.w + c) (nl.1 + p.R, nl.2), p.w + c, p.R + o⟩ := by
  obtain ⟨hc1, hc2⟩ := hcb
  rw [run_window] at hsucc
  refine ⟨?_, static_new p c o nl hc1 hc2 hS ?_⟩
  · -- the window
    show inW (run _ (p.w + c - 8) 17 (p.R + o)) = true
    rw [run_new]
    apply hws
    rcases (show c = -2 ∨ c = -1 ∨ c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl | rfl | rfl
    · -- c = -2
      have h : (if inS (rel [rl p 2, rl p 3, rl p 4, rl p 5, rl p 6, rl p 7, rl p 8]) && inS (rel [rl p 1, rl p 2, rl p 3, rl p 4, rl p 5, rl p 6, rl p 7]) = true then
          some ((nextL [rl p (-8), rl p (-7), rl p (-6), rl p (-5), rl p (-4), rl p (-3)]).flatMap fun l9 =>
            (nextL (l9 :: [rl p (-8), rl p (-7), rl p (-6), rl p (-5), rl p (-4)])).map fun l10 => shift o (l10 :: l9 :: [rl p (-8), rl p (-7), rl p (-6), rl p (-5), rl p (-4), rl p (-3), nl, rl p (-1), rl p 0, rl p 1, rl p 2, rl p 3, rl p 4, rl p 5, rl p 6]))
          else none) = some ws := hsucc
      split_ifs at h with hi
      simp only [Option.some.injEq] at h
      rw [← h]
      simp only [List.mem_flatMap, List.mem_map]
      refine ⟨rl p (-9), ?_, rl p (-10), ?_, ?_⟩
      · have := nextL_real hd p (-9) (hS _ (by left; omega)); simp at this; exact this
      · have := nextL_real hd p (-10) (hS _ (by left; omega)); simp at this; exact this
      · simp
    · -- c = -1
      have h : (if inS (rel [rl p 2, rl p 3, rl p 4, rl p 5, rl p 6, rl p 7, rl p 8]) = true then
          some ((nextL [rl p (-8), rl p (-7), rl p (-6), rl p (-5), rl p (-4), rl p (-3)]).map fun l9 => shift o (l9 :: [rl p (-8), rl p (-7), rl p (-6), rl p (-5), rl p (-4), rl p (-3), rl p (-2), nl, rl p 0, rl p 1, rl p 2, rl p 3, rl p 4, rl p 5, rl p 6, rl p 7]))
          else none) = some ws := hsucc
      split_ifs at h with hi
      simp only [Option.some.injEq] at h
      rw [← h]
      simp only [List.mem_map]
      refine ⟨rl p (-9), ?_, ?_⟩
      · have := nextL_real hd p (-9) (hS _ (by left; omega)); simp at this; exact this
      · simp
    · -- c = 0
      have h : some [shift o [rl p (-8), rl p (-7), rl p (-6), rl p (-5), rl p (-4), rl p (-3), rl p (-2), rl p (-1), nl, rl p 1, rl p 2, rl p 3, rl p 4, rl p 5, rl p 6, rl p 7, rl p 8]] = some ws := hsucc
      simp only [Option.some.injEq] at h
      rw [← h]
      simp
    · -- c = 1
      have h : (if inS (rel [rl p (-8), rl p (-7), rl p (-6), rl p (-5), rl p (-4), rl p (-3), rl p (-2)]) = true then
          some ((nextR [rl p 3, rl p 4, rl p 5, rl p 6, rl p 7, rl p 8]).map fun l9 => shift o ([rl p (-7), rl p (-6), rl p (-5), rl p (-4), rl p (-3), rl p (-2), rl p (-1), rl p 0, nl, rl p 2, rl p 3, rl p 4, rl p 5, rl p 6, rl p 7, rl p 8] ++ [l9]))
          else none) = some ws := hsucc
      split_ifs at h with hi
      simp only [Option.some.injEq] at h
      rw [← h]
      simp only [List.mem_map]
      refine ⟨rl p 9, ?_, ?_⟩
      · have := nextR_real hd p 3 (hS _ (by right; omega)); simp at this; exact this
      · simp
    · -- c = 2
      have h : (if (inS (rel [rl p (-8), rl p (-7), rl p (-6), rl p (-5), rl p (-4), rl p (-3), rl p (-2)]) && inS (rel [rl p (-7), rl p (-6), rl p (-5), rl p (-4), rl p (-3), rl p (-2), rl p (-1)])) = true then
          some ((nextR [rl p 3, rl p 4, rl p 5, rl p 6, rl p 7, rl p 8]).flatMap fun l9 =>
            (nextR ([rl p 4, rl p 5, rl p 6, rl p 7, rl p 8] ++ [l9])).map fun l10 => shift o ([rl p (-6), rl p (-5), rl p (-4), rl p (-3), rl p (-2), rl p (-1), rl p 0, rl p 1, nl, rl p 3, rl p 4, rl p 5, rl p 6, rl p 7, rl p 8] ++ [l9, l10]))
          else none) = some ws := hsucc
      split_ifs at h with hi
      simp only [Option.some.injEq] at h
      rw [← h]
      simp only [List.mem_flatMap, List.mem_map]
      refine ⟨rl p 9, ?_, rl p 10, ?_, ?_⟩
      · have := nextR_real hd p 3 (hS _ (by right; omega)); simp at this; exact this
      · have := nextR_real hd p 4 (hS _ (by right; omega)); simp at this; exact this
      · simp
  · -- the runs that have become static
    intro a ha hold
    rcases (show c = -2 ∨ c = -1 ∨ c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl | rfl | rfl
    · -- c = -2: a = w + 1 or w + 2
      have h : (if (inS (rel [rl p 2, rl p 3, rl p 4, rl p 5, rl p 6, rl p 7, rl p 8]) && inS (rel [rl p 1, rl p 2, rl p 3, rl p 4, rl p 5, rl p 6, rl p 7])) = true then
          some ((nextL [rl p (-8), rl p (-7), rl p (-6), rl p (-5), rl p (-4), rl p (-3)]).flatMap fun l9 =>
            (nextL (l9 :: [rl p (-8), rl p (-7), rl p (-6), rl p (-5), rl p (-4)])).map fun l10 => shift o (l10 :: l9 :: [rl p (-8), rl p (-7), rl p (-6), rl p (-5), rl p (-4), rl p (-3), nl, rl p (-1), rl p 0, rl p 1, rl p 2, rl p 3, rl p 4, rl p 5, rl p 6]))
          else none) = some ws := hsucc
      split_ifs at h with hi
      simp only [Bool.and_eq_true] at hi
      have e1 := rel7 p 2
      have e2 := rel7 p 1
      simp at e1 e2
      have h1 := inS_mem hd hi.1
      have h2 := inS_mem hd hi.2
      rw [e1] at h1
      rw [e2] at h2
      rcases (by omega : a = p.w + 2 ∨ a = p.w + 1) with rfl | rfl
      · exact h1
      · exact h2
    · -- c = -1: a = w + 2
      have h : (if inS (rel [rl p 2, rl p 3, rl p 4, rl p 5, rl p 6, rl p 7, rl p 8]) = true then
          some ((nextL [rl p (-8), rl p (-7), rl p (-6), rl p (-5), rl p (-4), rl p (-3)]).map fun l9 => shift o (l9 :: [rl p (-8), rl p (-7), rl p (-6), rl p (-5), rl p (-4), rl p (-3), rl p (-2), nl, rl p 0, rl p 1, rl p 2, rl p 3, rl p 4, rl p 5, rl p 6, rl p 7]))
          else none) = some ws := hsucc
      split_ifs at h with hi
      have e1 := rel7 p 2
      simp at e1
      have h1 := inS_mem hd hi
      rw [e1] at h1
      obtain rfl : a = p.w + 2 := by omega
      exact h1
    · exfalso; omega
    · -- c = 1: a = w - 8
      have h : (if inS (rel [rl p (-8), rl p (-7), rl p (-6), rl p (-5), rl p (-4), rl p (-3), rl p (-2)]) = true then
          some ((nextR [rl p 3, rl p 4, rl p 5, rl p 6, rl p 7, rl p 8]).map fun l9 => shift o ([rl p (-7), rl p (-6), rl p (-5), rl p (-4), rl p (-3), rl p (-2), rl p (-1), rl p 0, nl, rl p 2, rl p 3, rl p 4, rl p 5, rl p 6, rl p 7, rl p 8] ++ [l9]))
          else none) = some ws := hsucc
      split_ifs at h with hi
      have e1 := rel7 p (-8)
      simp at e1
      have h1 := inS_mem hd hi
      rw [e1] at h1
      obtain rfl : a = p.w + -8 := by omega
      exact h1
    · -- c = 2: a = w - 8 or w - 7
      have h : (if (inS (rel [rl p (-8), rl p (-7), rl p (-6), rl p (-5), rl p (-4), rl p (-3), rl p (-2)]) && inS (rel [rl p (-7), rl p (-6), rl p (-5), rl p (-4), rl p (-3), rl p (-2), rl p (-1)])) = true then
          some ((nextR [rl p 3, rl p 4, rl p 5, rl p 6, rl p 7, rl p 8]).flatMap fun l9 =>
            (nextR ([rl p 4, rl p 5, rl p 6, rl p 7, rl p 8] ++ [l9])).map fun l10 => shift o ([rl p (-6), rl p (-5), rl p (-4), rl p (-3), rl p (-2), rl p (-1), rl p 0, rl p 1, nl, rl p 3, rl p 4, rl p 5, rl p 6, rl p 7, rl p 8] ++ [l9, l10]))
          else none) = some ws := hsucc
      split_ifs at h with hi
      simp only [Bool.and_eq_true] at hi
      have e1 := rel7 p (-8)
      have e2 := rel7 p (-7)
      simp at e1 e2
      have h1 := inS_mem hd hi.1
      have h2 := inS_mem hd hi.2
      rw [e1] at h1
      rw [e2] at h2
      rcases (by omega : a = p.w + -8 ∨ a = p.w + -7) with rfl | rfl
      · exact h1
      · exact h2

/-- The side lemma, given that the two finite checks evaluate to true. -/
theorem sideLemma_of (hc : certOK () = true) (hd : dataOK () = true) : SideLemma := by
  intro p hp
  obtain ⟨hW, hS⟩ := hp
  obtain ⟨ws, hsucc, hws⟩ := good_of_inW hc hW
  cases hpick : pick (run p (p.w - 8) 17 p.R) with
  | none => simp [succs, hpick] at hsucc
  | some m =>
    obtain ⟨o, c⟩ := m
    have hP := (pick_iff p (o, c)).1 hpick
    have hcb : -2 ≤ c ∧ c ≤ 2 := by
      have hm := (isMove_iff (o, c)).1 hP.1
      have h : ∀ y ∈ moveOrder, -2 ≤ y.2 ∧ y.2 ≤ 2 := by decide
      exact h _ hm
    have hla := lineAt_window p c hcb.1 hcb.2
    cases hland : land (rl p c) o with
    | none => simp [succs, hpick, hla, hland] at hsucc
    | some nl =>
      have hL := (land_iff p c o nl).1 hland
      simp only [succs, hpick, hla, hland] at hsucc
      have key := inv_step hc hd p hW hS o c nl hcb ws hsucc hws
      refine ⟨⟨_, (o, c), _, hP, hL, rfl⟩, ?_⟩
      rintro q ⟨m', l', hP', hL', rfl⟩
      obtain rfl : m' = (o, c) := picks_unique hP' hP
      obtain rfl : l' = (nl.1 + p.R, nl.2) := lands_unique hL' hL
      exact key

end SpiderSide
