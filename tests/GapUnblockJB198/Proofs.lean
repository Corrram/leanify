import GapUnblockJB198.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB198.Proofs
open GapUnblockJB198 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X p
  exact Quotient.exists_rep p.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  rcases Prod.gameAdd_iff.mp p.2.2.2.2.property with h | h
  · exact Or.inr h.2
  · exact Or.inl h.2⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p
  exact Sym2.gameAdd_iff.mp p.2.2.property⟩

end GapUnblockJB198.Proofs
