import GapBraidedFunctorMapSquare.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapBraidedFunctorMapSquare.Proofs
open GapBraidedFunctorMapSquare Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.m
  let := S.n
  let := S.b
  let := S.e
  exact S.t.braided S.X S.Y⟩

end GapBraidedFunctorMapSquare.Proofs
