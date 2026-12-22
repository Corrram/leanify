import GapUnblockJB304.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB304.Proofs
open GapUnblockJB304 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ A
  exact ⟨A.data.isColimit₁⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ A
  exact ⟨A.data.isColimit₂⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ A
  exact A.data.isPushout.w⟩

end GapUnblockJB304.Proofs
