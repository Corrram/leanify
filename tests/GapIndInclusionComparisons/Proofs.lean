import GapIndInclusionComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapIndInclusionComparisons.Proofs
open GapIndInclusionComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  exact (CategoryTheory.Ind.yonedaCompInclusion (C := C)).hom_inv_id_app (A.F.obj A.j)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  let _ := A.h
  exact (CategoryTheory.Ind.limCompInclusion (C := C) (I := A.I)).hom_inv_id_app A.F⟩

end GapIndInclusionComparisons.Proofs
