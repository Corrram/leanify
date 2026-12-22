import GapUnblockJB612.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB612.Proofs
open GapUnblockJB612 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  let _ := z.cpx
  let _ := z.tower
  exact congrArg (fun f : WeakDual ℝ E => f z.x) ((WeakDual.extendRCLikeL (𝕜 := ℂ) (F := E)).symm_apply_apply z.f)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  let _ := z.cpx
  let _ := z.tower
  exact (WeakDual.extendRCLikeL (𝕜 := ℂ) (F := E)).symm_apply_apply z.f⟩

end GapUnblockJB612.Proofs
