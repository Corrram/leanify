import GapPostcompositionLimitComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapPostcompositionLimitComparisons.Proofs
open GapPostcompositionLimitComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let := S.has
  let := S.pr
  exact CategoryTheory.NatTrans.congr_app (CategoryTheory.limitCompWhiskeringRightIsoLimitComp_hom_whiskerRight_π S.F S.G S.j) S.X⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c S
  let := S.has
  let := S.pr
  exact CategoryTheory.NatTrans.congr_app (CategoryTheory.ι_colimitCompWhiskeringRightIsoColimitComp_hom S.F S.G S.j) S.X⟩

end GapPostcompositionLimitComparisons.Proofs
