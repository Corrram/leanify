import GapUnblockJB255.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB255.Proofs
open GapUnblockJB255 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro F h
  exact @WittVector.IsPoly₂.diag F.p (@F.op) h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro F h
  exact @WittVector.IsPoly.comp F.p (@F.op) (@F.op) h h⟩

end GapUnblockJB255.Proofs
