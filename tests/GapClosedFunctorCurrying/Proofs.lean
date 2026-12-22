import GapClosedFunctorCurrying.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapClosedFunctorCurrying.Proofs
open GapClosedFunctorCurrying Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC h A
  let _ := A.m
  let _ := A.h
  exact (CategoryTheory.MonoidalClosed.FunctorCategory.homEquiv (F₁ := A.F) (F₂ := A.G) (F₃ := A.H)).symm_apply_apply A.f⟩

end GapClosedFunctorCurrying.Proofs
