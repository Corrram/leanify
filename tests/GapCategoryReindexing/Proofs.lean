import GapCategoryReindexing.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCategoryReindexing.Proofs
open GapCategoryReindexing Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i P
  exact Iso.isIso_hom (JFTNfPrecompComparisonOf P).2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i E
  exact Iso.isIso_hom (JFTNfEvalComparisonOf E).2⟩

end GapCategoryReindexing.Proofs
