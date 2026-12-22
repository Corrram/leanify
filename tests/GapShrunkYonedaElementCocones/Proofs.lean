import GapShrunkYonedaElementCocones.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapShrunkYonedaElementCocones.Proofs
open GapShrunkYonedaElementCocones Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  change S.F.map (shrinkYonedaObjObjEquiv.{0} (Y := Opposite.op S.x.obj) (X := S.X) ((shrinkYonedaObjObjEquiv (Y := Opposite.op S.x.obj) (X := S.X)).symm S.f)) S.x.val = _
  rw [Equiv.apply_symm_apply]⟩

end GapShrunkYonedaElementCocones.Proofs
