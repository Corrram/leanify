import GapUnblockJB152.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB152.Proofs
open GapUnblockJB152 Leanify.Types
open scoped Classical

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ _ x
  exact (NumberField.mixedEmbedding.homeoRealMixedSpacePolarSpace K).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ _ i
  exact (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis K).norm_eq_one i⟩

end GapUnblockJB152.Proofs
