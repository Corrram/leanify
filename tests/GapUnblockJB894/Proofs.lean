import GapUnblockJB894.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB894.Proofs
open GapUnblockJB894 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ z
  exact Matrix.det_fromBlocks_zero₂₁ _ _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ z
  exact Matrix.det_fromBlocks_zero₁₂ _ _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ z
  exact ⟨(Matrix.fromBlocksZero₂₁InvertibleEquiv _ _ _).nonempty_congr, (Matrix.fromBlocksZero₂₁InvertibleEquiv z.A z.B z.D).bijective⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro K _ z
  exact ⟨(Matrix.fromBlocksZero₁₂InvertibleEquiv _ _ _).nonempty_congr, (Matrix.fromBlocksZero₁₂InvertibleEquiv z.A z.C z.D).bijective⟩⟩

end GapUnblockJB894.Proofs
