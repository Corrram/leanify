import GapUnblockJB238.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB238.Proofs
open GapUnblockJB238 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ _ s
  exact s.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro t
  exact (Int.cast_add t.2.p t.1).symm.trans (congrArg (fun z : ℤ => (z : ℝ)) t.2.hpq)⟩

end GapUnblockJB238.Proofs
