import GapUnblockJB318.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB318.Proofs
open GapUnblockJB318 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro D
  exact ⟨D.isLimit⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro D
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C i
  exact C.1.isLimit.fac C.2 i⟩

end GapUnblockJB318.Proofs
