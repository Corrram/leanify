import GapUnblockJB141.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB141.Proofs
open GapUnblockJB141 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro G _ p
  exact p.inv'⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro G _ p
  exact p.neg'⟩

end GapUnblockJB141.Proofs
