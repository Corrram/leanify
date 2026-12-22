import GapTriangleClosure.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapTriangleClosure.Proofs
open GapTriangleClosure Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c p z t A h
  let _ : CategoryTheory.ObjectProperty.IsTriangulated (VZObjProp A) := h
  exact (inferInstance : CategoryTheory.ObjectProperty.IsTriangulatedClosed₁ (VZObjProp A))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c p z t A h
  let _ : CategoryTheory.ObjectProperty.IsTriangulated (VZObjProp A) := h
  exact (inferInstance : CategoryTheory.ObjectProperty.IsTriangulatedClosed₂ (VZObjProp A))⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c p z t A h
  let _ : CategoryTheory.ObjectProperty.IsTriangulated (VZObjProp A) := h
  exact (inferInstance : CategoryTheory.ObjectProperty.IsTriangulatedClosed₃ (VZObjProp A))⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C c p z t A h X w
  exact ⟨1,w⟩⟩

end GapTriangleClosure.Proofs
