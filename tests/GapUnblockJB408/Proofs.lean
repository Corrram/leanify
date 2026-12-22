import GapUnblockJB408.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB408.Proofs
open GapUnblockJB408 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro f
  exact Real.Lp.fourierTransformCLM_apply f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro f
  exact Real.Lp.fourierTransformInvCLM_apply f⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro f
  rfl⟩

end GapUnblockJB408.Proofs
