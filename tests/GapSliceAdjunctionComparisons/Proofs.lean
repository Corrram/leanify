import GapSliceAdjunctionComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSliceAdjunctionComparisons.Proofs
open GapSliceAdjunctionComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.a
  let := S.b
  let := S.c
  exact CategoryTheory.ChosenPullbacksAlong.unit_pullbackComp_hom S.f S.g⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC S
  let := S.a
  let := S.b
  let := S.c
  let := S.d
  let := S.e
  let := S.h
  exact CategoryTheory.ExponentiableMorphism.unit_pushforwardComp_hom S.f S.g⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C hC S
  let := S.a
  let := S.d
  exact CategoryTheory.ExponentiableMorphism.unit_pushforwardId_hom S.X⟩

end GapSliceAdjunctionComparisons.Proofs
