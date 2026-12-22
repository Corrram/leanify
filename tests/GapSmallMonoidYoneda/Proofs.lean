import GapSmallMonoidYoneda.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSmallMonoidYoneda.Proofs
open GapSmallMonoidYoneda Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c m S
  exact (open CategoryTheory.MonObj in ((CategoryTheory.shrinkYonedaMonObjObjEquiv.{0} (M := S.M) (Y := Opposite.op S.Y)).symm_apply_eq.mp (CategoryTheory.shrinkYonedaMonObjObjEquiv_symm_comp.{0} (M := S.M) S.u S.f)).symm)⟩

end GapSmallMonoidYoneda.Proofs
