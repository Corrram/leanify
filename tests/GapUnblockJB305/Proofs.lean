import GapUnblockJB305.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB305.Proofs
open GapUnblockJB305 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ S
  exact (JBSuccessorAttachmentOf S).data.isPushout⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ P i _
  rfl⟩

end GapUnblockJB305.Proofs
