import GapNormalizationComparison.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapNormalizationComparison.Proofs
open GapNormalizationComparison Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i T ht E he
  subst T E
  exact ⟨FreeMonoidalCategory.normalizeIso _⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i A h
  exact Iso.isIso_hom A⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  rename_i A h
  subst A
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intros
  rfl⟩

end GapNormalizationComparison.Proofs
