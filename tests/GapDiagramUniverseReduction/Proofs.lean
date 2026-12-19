import GapDiagramUniverseReduction.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDiagramUniverseReduction.Proofs
open GapDiagramUniverseReduction Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A
  let _ := A.2.down
  let _ : CategoryTheory.FunctorToTypes.Small.{1} A.1 := fun X => by infer_instance
  exact ⟨CategoryTheory.FunctorToTypes.shrinkCompUliftFunctorIso.{0,1,1,0,0} A.1⟩⟩

end GapDiagramUniverseReduction.Proofs
