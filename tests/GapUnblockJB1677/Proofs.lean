import GapUnblockJB1677.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1677.Proofs
open GapUnblockJB1677 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact ((AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso (CategoryTheory.Functor.id AddCommGrpCat.{0})).app z.Y).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact ((AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso (CategoryTheory.Functor.id AddCommGrpCat.{0})).app z.Y).inv_hom_id⟩

end GapUnblockJB1677.Proofs
