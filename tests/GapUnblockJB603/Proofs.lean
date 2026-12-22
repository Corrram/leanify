import GapUnblockJB603.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB603.Proofs
open GapUnblockJB603 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  rw [CompactlySupportedContinuousMap.toReal_apply, CompactlySupportedContinuousMap.nnrealPart_apply]
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z
  exact CompactlySupportedContinuousMap.nnrealPart_sub_nnrealPart_neg z.f⟩

end GapUnblockJB603.Proofs
