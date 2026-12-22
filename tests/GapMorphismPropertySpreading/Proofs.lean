import GapMorphismPropertySpreading.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapMorphismPropertySpreading.Proofs
open GapMorphismPropertySpreading Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S h
  exact (CategoryTheory.MorphismProperty.single_le_iff S.P S.f).mp h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c S h
  exact (CategoryTheory.MorphismProperty.single_le_iff S.P S.f).mpr h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c S h
  let := S.filt
  exact CategoryTheory.MorphismProperty.PreIndSpreads.exists_isPushout (self := h) S.colim S.f S.mem⟩

end GapMorphismPropertySpreading.Proofs
