import GapSheafPullbackTriangles.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSheafPullbackTriangles.Proofs
open GapSheafPullbackTriangles Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.a
  let := S.c
  let := S.r
  exact (S.G.sheafAdjunctionContinuous S.A S.J S.K).left_triangle_components S.X⟩

end GapSheafPullbackTriangles.Proofs
