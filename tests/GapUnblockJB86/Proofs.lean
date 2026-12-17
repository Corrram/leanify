import GapUnblockJB86.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB86.Proofs
open GapUnblockJB86 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro P
  exact P.hk⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro P h
  exact IsStrongFEPair.symm h⟩

end GapUnblockJB86.Proofs
