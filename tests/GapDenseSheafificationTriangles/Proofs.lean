import GapDenseSheafificationTriangles.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDenseSheafificationTriangles.Proofs
open GapDenseSheafificationTriangles Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.a
  let := S.b
  let := S.h
  let := S.e
  exact (CategoryTheory.Functor.IsDenseSubsite.sheafifyOfIsEquivalenceCompIso S.J S.K S.G S.A).hom_inv_id_app S.P⟩

end GapDenseSheafificationTriangles.Proofs
