import GapUnblockJB1658.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1658.Proofs
open GapUnblockJB1658 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact congrArg z.f (CategoryTheory.ConcreteCategory.congr_hom (TopCat.singularHomology₀Iso_sigma_desc_id z.X z.R) z.x)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact TopCat.singularHomology₀Iso_sigma_desc_id _ _⟩

end GapUnblockJB1658.Proofs
