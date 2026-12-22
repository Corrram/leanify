import GapFilteredDiagramElements.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapFilteredDiagramElements.Proofs
open GapFilteredDiagramElements Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A
  let _ := A.filtered
  exact iff_of_eq (congrFun (congrFun (CategoryTheory.Limits.Types.FilteredColimit.rel_eq_eqvGen_colimitTypeRel A.F).symm A.x) A.y)⟩

end GapFilteredDiagramElements.Proofs
