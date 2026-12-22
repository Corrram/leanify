import GapUnblockJB1659.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1659.Proofs
open GapUnblockJB1659 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact CategoryTheory.ConcreteCategory.congr_hom (z.X.singularHomology₀Iso z.R).hom_inv_id z.x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact (z.X.singularHomology₀Iso z.R).inv_hom_id⟩

end GapUnblockJB1659.Proofs
