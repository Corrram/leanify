import GapUnblockJB230.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB230.Proofs
open GapUnblockJB230 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro i
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro i
  exact ⟨i.2.1.generators i.2.2⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro i
  exact ⟨i.1.2.presentation i.2⟩⟩

end GapUnblockJB230.Proofs
