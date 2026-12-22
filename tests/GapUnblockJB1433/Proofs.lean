import GapUnblockJB1433.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1433.Proofs
open GapUnblockJB1433 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.ca
  exact spec_cfcₙAux (𝕜 := ℂ) (p₁ := IsStarNormal) (p := IsStarNormal) Unitization.isStarNormal_inr z.x z.h z.f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.ca
  exact cfcₙAux_mem_range_inr (𝕜 := ℂ) (p₁ := IsStarNormal) (p := IsStarNormal) Unitization.isStarNormal_inr z.x z.h z.f⟩

end GapUnblockJB1433.Proofs
