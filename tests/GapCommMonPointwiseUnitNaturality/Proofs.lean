import GapCommMonPointwiseUnitNaturality.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCommMonPointwiseUnitNaturality.Proofs
open GapCommMonPointwiseUnitNaturality Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.m
  let := S.b
  exact (Monoidal.CommMonFunctorCategoryEquivalence.unitIso (C := C) (D := S.D)).hom.naturality S.f⟩

end GapCommMonPointwiseUnitNaturality.Proofs
