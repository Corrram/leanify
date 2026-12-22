import GapSetPowerComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSetPowerComparisons.Proofs
open GapSetPowerComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC h A
  let _ := A.h
  exact (CategoryTheory.MonoidalFunctor.mapPi A.F A.n A.X).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  exact (CategoryTheory.Limits.Types.limNatIsoSectionsFunctor (J := C)).hom_inv_id_app A.F⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C hC A
  let _ := A.h
  exact (CategoryTheory.Limits.Types.isColimitPUnitCocone.{0} C).desc_self⟩

end GapSetPowerComparisons.Proofs
