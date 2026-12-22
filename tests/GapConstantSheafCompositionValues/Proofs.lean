import GapConstantSheafCompositionValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapConstantSheafCompositionValues.Proofs
open GapConstantSheafCompositionValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.e
  let := S.p
  let := S.q
  let := S.u
  let := S.v
  exact ((constantCommuteCompose S.J S.U).app S.X).hom_inv_id⟩

end GapConstantSheafCompositionValues.Proofs
