import GapCorepresentableWeightedLimits.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCorepresentableWeightedLimits.Proofs
open GapCorepresentableWeightedLimits Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  exact (CategoryTheory.Limits.weightedLimObjCoyonedaObjIso (C := C) A.2.1).hom_inv_id_app A.2.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  exact (CategoryTheory.Limits.weightedLimObjCoyonedaObjIso (C := C) A.2.1).inv_hom_id_app A.2.2⟩

end GapCorepresentableWeightedLimits.Proofs
