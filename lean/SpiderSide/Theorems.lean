/-
Side lemma of the Spider: the theorem.

The two finite checks are evaluated with `native_decide`, which runs compiled code and trusts the Lean
compiler (axiom `Lean.ofReduceBool`, and `Lean.trustCompiler`). Everything else is checked by the kernel.
-/
import SpiderSide.Main

namespace SpiderSide

/-- The pattern tables are consistent (1,102 patterns). -/
theorem dataOK_true : dataOK () = true := by native_decide

/-- The certificate passes: 17,715,362 windows, 117,843,251 cases. -/
theorem certOK_true : certOK () = true := by native_decide

/-- The side lemma of the Spider. -/
theorem side_lemma : SideLemma := sideLemma_of certOK_true dataOK_true

end SpiderSide
