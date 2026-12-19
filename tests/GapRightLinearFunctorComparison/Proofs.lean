import GapRightLinearFunctorComparison.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapRightLinearFunctorComparison.Proofs
open GapRightLinearFunctorComparison Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.m
  let := S.d
  let := S.e
  let := S.u
  let := S.v
  exact S.t.μᵣ_comp_δᵣ S.Y S.X⟩

end GapRightLinearFunctorComparison.Proofs
