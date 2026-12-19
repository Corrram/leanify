import GapUnblockJB754.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB754.Proofs
open GapUnblockJB754 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact (ContinuousLinearEquiv.piRing (𝕜 := ℝ) (E := E) (Fin z.n)).symm_apply_apply z.f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  exact z.a.mkContinuous_norm_le z.hc z.bound⟩

end GapUnblockJB754.Proofs
