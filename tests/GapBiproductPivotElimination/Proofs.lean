import GapBiproductPivotElimination.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapBiproductPivotElimination.Proofs
open GapBiproductPivotElimination Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC h A
  let _ := A.h
  let _ := A.p
  exact (CategoryTheory.Biprod.gaussian A.f).2.2.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC h A
  let _ := A.h
  let _ := A.p
  exact (CategoryTheory.Biprod.gaussian' A.a A.b A.c A.d).2.2.2⟩

end GapBiproductPivotElimination.Proofs
