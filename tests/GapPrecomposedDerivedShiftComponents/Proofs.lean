import GapPrecomposedDerivedShiftComponents.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapPrecomposedDerivedShiftComponents.Proofs
open GapPrecomposedDerivedShiftComponents Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.e
  let := S.a
  let := S.b
  let := S.u
  let := S.v
  exact Functor.IsRightDerivedFunctor.precomposeShiftNatTrans_app S.G S.α S.i S.X⟩

end GapPrecomposedDerivedShiftComponents.Proofs
