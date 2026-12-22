import GapUnblockJB1688.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1688.Proofs
open GapUnblockJB1688 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  have h : (AugmentedSimplexCategory.tensorHomOf (CategoryTheory.CategoryStruct.id z.X) (CategoryTheory.CategoryStruct.id z.Y)) = CategoryTheory.CategoryStruct.id _ := AugmentedSimplexCategory.tensor_id (.of z.X) (.of z.Y)
  exact congrArg (fun f : Quiver.Hom (AugmentedSimplexCategory.tensorObjOf z.X z.Y) (AugmentedSimplexCategory.tensorObjOf z.X z.Y) => ((f.toOrderHom z.i).val : ℝ)) h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact AugmentedSimplexCategory.tensor_id (.of z.X) (.of z.Y)⟩

end GapUnblockJB1688.Proofs
