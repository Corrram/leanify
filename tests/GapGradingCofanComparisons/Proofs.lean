import GapGradingCofanComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapGradingCofanComparisons.Proofs
open GapGradingCofanComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.h
  exact GradedObject.CofanMapObjFun.inj_iso_hom S.t S.i S.e⟩

end GapGradingCofanComparisons.Proofs
