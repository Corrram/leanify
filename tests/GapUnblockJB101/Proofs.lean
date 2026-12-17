import GapUnblockJB101.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB101.Proofs
open GapUnblockJB101 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro a d rfl n rfl
  exact Nat.cast_le.mpr a.2.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro a
  rfl⟩

end GapUnblockJB101.Proofs
