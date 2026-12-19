import GapTriangulatedGeneration.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapTriangulatedGeneration.Proofs
open GapTriangulatedGeneration Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c p z t A h
  exact CategoryTheory.ObjectProperty.IsStrongTriangulatedGenerator.isClassicalTriangulatedGenerator (VZObjProp A) h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c p z t A X h
  exact CategoryTheory.ObjectProperty.le_shiftClosure (A := ℤ) (VZObjProp A) X h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c p z t A X h
  exact CategoryTheory.ObjectProperty.triangEnvelopeIter_le_triangEnvelope (VZObjProp A.1) A.2 X h⟩

end GapTriangulatedGeneration.Proofs
