import GapExtensiveSheafComparisonTriangleValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapExtensiveSheafComparisonTriangleValues.Proofs
open GapExtensiveSheafComparisonTriangleValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.e
  let := S.p
  let := S.r
  let := S.f
  let := S.a
  let := S.b
  let := S.i
  let := S.j
  let := S.k
  let := S.q
  let := S.l
  exact ((coherentTopology.equivalence' S.F S.E).counitIso.app S.P).hom_inv_id⟩

end GapExtensiveSheafComparisonTriangleValues.Proofs
