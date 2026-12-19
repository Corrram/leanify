import GapUnblockJB1432.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1432.Proofs
open GapUnblockJB1432 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.ca
  exact congrArg (fun y : Unitization ℂ z.A => ‖y‖) (cfcₙAux_id (𝕜 := ℂ) (p₁ := IsStarNormal) (p := IsStarNormal) Unitization.isStarNormal_inr z.x z.h)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.ca
  exact cfcₙAux_injective (𝕜 := ℂ) (p₁ := IsStarNormal) (p := IsStarNormal) Unitization.isStarNormal_inr z.x z.h⟩

end GapUnblockJB1432.Proofs
