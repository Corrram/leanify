import GapUnblockJB514.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB514.Proofs
open GapUnblockJB514 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro t
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; exact Circle.centeredArc_zero⟩

end GapUnblockJB514.Proofs
