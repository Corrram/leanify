import GapMayerVietorisGluingValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapMayerVietorisGluingValues.Proofs
open GapMayerVietorisGluingValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.j
  exact Prod.ext (S.h.map_f₂₄_op_glue S.x S.y S.w) (S.h.map_f₃₄_op_glue S.x S.y S.w)⟩

end GapMayerVietorisGluingValues.Proofs
