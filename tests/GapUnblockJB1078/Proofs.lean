import GapUnblockJB1078.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1078.Proofs
open GapUnblockJB1078 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact congrArg z.w (SSet.StrictSegal.isPointwiseRightKanExtensionAt.fac_aux₃ z.h z.s z.x z.f)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact ⟨z.h.isPointwiseRightKanExtensionAt z.n⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact ⟨z.h.isPointwiseRightKanExtension⟩⟩

end GapUnblockJB1078.Proofs
