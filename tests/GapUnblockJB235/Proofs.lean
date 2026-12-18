import GapUnblockJB235.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB235.Proofs
open GapUnblockJB235 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro f h
  exact h.1⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro f h
  let := f.aff
  have : AlgebraicGeometry.IsAffine f.X := h.1
  refine ⟨this, ?_⟩
  rw [AlgebraicGeometry.Scheme.Hom.appTop, AlgebraicGeometry.Scheme.Hom.app_eq_appLE]
  exact h.2 ⟨_, AlgebraicGeometry.isAffineOpen_top _⟩⟩


open CategoryTheory AlgebraicGeometry

theorem satisfied0 : satisfiable0 := by
  let X := Spec (CommRingCat.of ℤ)
  exact ⟨⟨X,X,𝟙 X,fun _ => True⟩,inferInstance,True.intro⟩

theorem satisfied1 : satisfiable1 := by
  let X := Spec (CommRingCat.of ℤ)
  exact ⟨⟨X,X,𝟙 X,fun _ => True⟩,inferInstance,fun _ => True.intro⟩

end GapUnblockJB235.Proofs
