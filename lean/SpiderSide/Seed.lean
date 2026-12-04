/-
Side lemma of the Spider: the window set is not empty. The seed, a window of the real walk, is in it.
-/
import SpiderSide.Theorems

namespace SpiderSide

theorem seed_inW : inW seed = true := by
  have h := certOK_true
  unfold certOK certOKWith at h
  simp only [Bool.and_eq_true] at h
  exact h.1

end SpiderSide
