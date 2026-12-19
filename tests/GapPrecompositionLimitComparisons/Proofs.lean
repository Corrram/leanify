import GapPrecompositionLimitComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapPrecompositionLimitComparisons.Proofs
open GapPrecompositionLimitComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let := S.has
  exact CategoryTheory.NatTrans.congr_app (CategoryTheory.Limits.limitCompWhiskeringLeftIsoCompLimit_hom_whiskerLeft_π S.F S.G S.j) S.X⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c S
  let := S.has
  exact CategoryTheory.NatTrans.congr_app (CategoryTheory.Limits.ι_colimitCompWhiskeringLeftIsoCompColimit_hom S.F S.G S.j) S.X⟩

end GapPrecompositionLimitComparisons.Proofs
