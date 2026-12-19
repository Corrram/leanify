import GapStructureArrowSlices.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapStructureArrowSlices.Proofs
open GapStructureArrowSlices Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A h
  let _ := A.sx
  let _ := A.sy
  have t := A.compat
  have : CategoryTheory.IsIso A.f := h
  exact (inferInstance : CategoryTheory.IsIso (CategoryTheory.OverClass.asOverHom A.B A.f))⟩

end GapStructureArrowSlices.Proofs
