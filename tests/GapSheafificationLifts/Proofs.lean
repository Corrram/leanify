import GapSheafificationLifts.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSheafificationLifts.Proofs
open GapSheafificationLifts Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A
  obtain ⟨⟨D,J,h,P,Q⟩,f⟩ := A
  let _ := h
  dsimp only [JFShLURestrictOf, JFShLULiftOf]
  rw [CategoryTheory.toSheafify_sheafifyLift]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c B
  obtain ⟨⟨D,J,h,P,Q⟩,g⟩ := B
  let _ := h
  dsimp only [JFShLURestrictOf, JFShLULiftOf]
  rw [← CategoryTheory.sheafifyLift_unique J (CategoryTheory.toSheafify J P ≫ g) Q.property g rfl]⟩

end GapSheafificationLifts.Proofs
