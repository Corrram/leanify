import GapCreatedCoequalizerComparison.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCreatedCoequalizerComparison.Proofs
open GapCreatedCoequalizerComparison Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.w
  exact ((S.t.out S.f S.g).lifts S.A S.h).validLift.hom_inv_id⟩

end GapCreatedCoequalizerComparison.Proofs
