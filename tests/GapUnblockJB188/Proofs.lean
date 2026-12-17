import GapUnblockJB188.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB188.Proofs
open GapUnblockJB188 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ p
  exact fun h => le_antisymm (p.property.2 h.2) (p.property.1 h.1)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ p x hx y hy
  by_cases h : x = y
  · exact Or.inl (le_of_eq h)
  exact p.isChain' hx hy h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ p
  exact p.compl_I_eq_F.symm⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X _ x
  exact x.2.property.closure_eq⟩

end GapUnblockJB188.Proofs
