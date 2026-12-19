import GapCartesianSlices.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCartesianSlices.Proofs
open GapCartesianSlices Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c h X Y
  exact (inferInstance : CategoryTheory.IsIso (𝟙 (CategoryTheory.MonoidalCategoryStruct.tensorObj X Y)))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c h X
  rfl⟩

end GapCartesianSlices.Proofs
