import GapUnblockJB316.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB316.Proofs
open GapUnblockJB316 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro x
  exact Nat.cast_lt.mpr (lt_of_lt_of_eq x.2.2.2.index.isLt x.2.2.2.hd.symm)⟩

end GapUnblockJB316.Proofs
