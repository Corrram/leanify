import GapUnblockJB240.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB240.Proofs
open GapUnblockJB240 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ _ E
  exact Int.cast_ofNat 2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ _ E
  exact Int.cast_ofNat 2⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ _ E
  exact Int.cast_ofNat 2⟩

end GapUnblockJB240.Proofs
