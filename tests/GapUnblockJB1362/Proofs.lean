import GapUnblockJB1362.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1362.Proofs
open GapUnblockJB1362 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.dec
  exact congrArg (fun n : ℕ => (n : ℝ)) ((Sym2.card_toFinset_of_not_isDiag z.e (z.G.not_isDiag_of_mem_edgeSet z.he)).trans z.e.card_toMultiset.symm)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.dec
  exact Or.inl ⟨z.v, rfl⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  let _ := z.dec
  exact Or.inr ⟨z.e, z.he, rfl⟩⟩

end GapUnblockJB1362.Proofs
