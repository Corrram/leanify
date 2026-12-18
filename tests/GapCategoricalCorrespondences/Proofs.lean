import GapCategoricalCorrespondences.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCategoricalCorrespondences.Proofs
open GapCategoricalCorrespondences Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C A
  exact (CategoryTheory.enrichedCategoryTypeEquivCategory C).apply_symm_apply A⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro A
  exact (CategoryTheory.Limits.Types.Small.productIso A.2).toEquiv.bijective⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro A
  exact (CategoryTheory.Iso.trans A.2 CategoryTheory.Limits.Types.initialIso).toEquiv.bijective⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro A
  exact (CategoryTheory.Iso.trans A.2 CategoryTheory.Limits.Types.terminalIso).toEquiv.bijective⟩

end GapCategoricalCorrespondences.Proofs
