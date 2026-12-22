import GapUnblockJB83.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB83.Proofs
open GapUnblockJB83 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro K _ _ v _ ⟨w, x⟩ _
  simp⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ _ y
  exact neg_neg y⟩

end GapUnblockJB83.Proofs
