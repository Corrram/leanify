import GapUnblockJB220.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB220.Proofs
open GapUnblockJB220 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro t
  exact Nat.cast_nonneg t.1⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  exact ⟨p.1.2.2.2.2 p.2.1 p.2.2⟩⟩

end GapUnblockJB220.Proofs
