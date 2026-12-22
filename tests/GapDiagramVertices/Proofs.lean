import GapDiagramVertices.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDiagramVertices.Proofs
open GapDiagramVertices Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A B J X h
  exact CategoryTheory.ObjectProperty.limitsOfShape_monotone (P := VZObjProp A) (Q := VZObjProp B) J h.1 X h.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c A B J X h
  exact CategoryTheory.ObjectProperty.colimitsOfShape_monotone (P := VZObjProp A) (Q := VZObjProp B) J h.1 X h.2⟩

end GapDiagramVertices.Proofs
