import GapSetComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSetComparisons.Proofs
open GapSetComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C A
  exact CategoryTheory.Iso.hom_inv_id_apply _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C A
  exact CategoryTheory.Iso.hom_inv_id_apply _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C A
  exact CategoryTheory.Iso.hom_inv_id_apply _ _⟩

end GapSetComparisons.Proofs
