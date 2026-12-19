import GapDenseSectionRestriction.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDenseSectionRestriction.Proofs
open GapDenseSectionRestriction Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.a
  let := S.b
  exact CategoryTheory.Functor.IsCoverDense.Types.appHom_valid_glue (G := S.G) (ℱ := S.P) (ℱ' := S.F) S.η S.f.op⟩

end GapDenseSectionRestriction.Proofs
