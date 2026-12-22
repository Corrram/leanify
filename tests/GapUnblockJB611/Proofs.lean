import GapUnblockJB611.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB611.Proofs
open GapUnblockJB611 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  let _ := z.cpx
  let _ := z.tower
  exact Module.Dual.re_extendRCLike_apply (𝕜 := ℂ) z.f z.x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  let _ := z.cpx
  let _ := z.tower
  exact (Module.Dual.extendRCLikeₗ (𝕜 := ℂ) (F := E)).symm_apply_apply z.f⟩

end GapUnblockJB611.Proofs
