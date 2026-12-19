import GapUnblockJB615.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB615.Proofs
open GapUnblockJB615 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact congrArg (fun x : ℂ => ‖x‖) (ZMod.dft_apply_zero z.f)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact ZMod.dft.symm_apply_apply z.f⟩

end GapUnblockJB615.Proofs
