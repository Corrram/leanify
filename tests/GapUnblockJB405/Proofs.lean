import GapUnblockJB405.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB405.Proofs
open GapUnblockJB405 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ _ p
  simp only [HomotopicalAlgebra.weakEquivalence_iff]
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ _ p
  simp only [HomotopicalAlgebra.weakEquivalence_iff]
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ _ p
  exact inferInstanceAs (CategoryTheory.IsIso (HomotopicalAlgebra.BifibrantObject.toHoCat.map (CategoryTheory.CategoryStruct.id p)))⟩

end GapUnblockJB405.Proofs
