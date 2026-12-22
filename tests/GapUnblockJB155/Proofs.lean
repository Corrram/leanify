import GapUnblockJB155.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB155.Proofs
open GapUnblockJB155 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro x
  rcases x with ⟨q, x⟩
  exact congrArg (Sigma.mk q) (neg_neg x)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ f
  exact Nat.cast_pos.mpr f.n.property⟩

end GapUnblockJB155.Proofs
