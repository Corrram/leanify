import GapGradedTensorAssociators.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapGradedTensorAssociators.Proofs
open GapGradedTensorAssociators Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c m A
  let _ := A.mon
  let _ := A.ab
  let _ := A.bc
  let _ := A.abc
  let _ := A.bca
  let _ := A.l
  let _ := A.r
  exact ((CategoryTheory.GradedObject.eval A.i).mapIso (CategoryTheory.GradedObject.Monoidal.associator A.X A.Y A.Z)).isIso_hom⟩

end GapGradedTensorAssociators.Proofs
