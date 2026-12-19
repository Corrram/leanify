import GapUnblockJB1376.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1376.Proofs
open GapUnblockJB1376 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact (StrongDual.extendRCLikeₗᵢ (𝕜 := ℂ) (F := ℂ)).norm_map z.f⟩

end GapUnblockJB1376.Proofs
