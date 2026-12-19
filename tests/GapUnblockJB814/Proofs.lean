import GapUnblockJB814.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB814.Proofs
open GapUnblockJB814 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact congrArg z.w (CategoryTheory.ConcreteCategory.congr_hom (CategoryTheory.Iso.hom_inv_id_app z.e _) z.s)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact TopCat.Presheaf.SheafConditionEqualizerProducts.w _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  exact (TopCat.Presheaf.isSheaf_iff_isSheafEqualizerProducts _).mp z.F.property⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro z
  exact Subsingleton.elim _ _⟩

end GapUnblockJB814.Proofs
