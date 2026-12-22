import GapInternalHomComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapInternalHomComparisons.Proofs
open GapInternalHomComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  let _ := A.a
  let _ := A.b
  let _ := A.r
  let _ := A.e
  exact (CategoryTheory.exponentialIdealReflective A.i A.X).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC h A
  let _ := A.m
  let _ := A.h
  let _ := A.t
  exact ((CategoryTheory.MonoidalClosed.FunctorCategory.adj A.F).homEquiv A.G A.H).symm_apply_apply A.f⟩

end GapInternalHomComparisons.Proofs
