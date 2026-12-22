import GapUnblockJB129.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB129.Proofs
open GapUnblockJB129 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro f
  exact f.2.rIn_lt_rOut⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C
  exact C.2.locallyFinite'⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro B
  exact B.symmetric⟩

end GapUnblockJB129.Proofs
