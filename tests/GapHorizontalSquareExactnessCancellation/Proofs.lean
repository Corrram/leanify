import GapHorizontalSquareExactnessCancellation.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapHorizontalSquareExactnessCancellation.Proofs
open GapHorizontalSquareExactnessCancellation Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.a
  let := S.b
  let := S.d
  let := S.e
  let := S.h
  let := S.s
  let := S.z
  exact CategoryTheory.TwoSquare.GuitartExact.hComp'_iff_of_essSurj S.w S.t S.u S.v⟩

end GapHorizontalSquareExactnessCancellation.Proofs
