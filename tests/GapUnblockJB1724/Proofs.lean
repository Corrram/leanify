import GapUnblockJB1724.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1724.Proofs
open GapUnblockJB1724 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.cat
  let _ := z.e
  exact congrArg z.v (CategoryTheory.ConcreteCategory.congr_hom ((CategoryTheory.SimplicialNerve z.C).map_id z.n) z.x)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.cat
  let _ := z.e
  exact (CategoryTheory.SimplicialNerve z.C).map_id _⟩

end GapUnblockJB1724.Proofs
