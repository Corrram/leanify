import GapUnblockJB116.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB116.Proofs
open GapUnblockJB116 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ p
  exact Quotient.sound ⟨TopCat.pathEquiv (X := TopCat.of X) p.2.2⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ x a _
  exact Nat.cast_pos.mpr (Nat.succ_pos _)⟩

end GapUnblockJB116.Proofs
