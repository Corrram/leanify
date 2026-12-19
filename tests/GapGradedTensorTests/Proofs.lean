import GapGradedTensorTests.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapGradedTensorTests.Proofs
open GapGradedTensorTests Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c h A e
  let _ := A.add
  let _ := A.inner
  let _ := A.outer
  intro _ _ _ j B f g k
  exact CategoryTheory.GradedObject.Monoidal.tensorObj₃'_ext (X₁ := A.X) (X₂ := A.Y) (X₃ := A.Z) (H := e) f g k⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c h A e
  let _ := A.add
  let _ := A.inner
  let _ := A.outer
  intro _ _ _ j B f g k
  exact CategoryTheory.GradedObject.Monoidal.tensorObj₃_ext (X₁ := A.X) (X₂ := A.Y) (X₃ := A.Z) (H := e) f g k⟩

end GapGradedTensorTests.Proofs
