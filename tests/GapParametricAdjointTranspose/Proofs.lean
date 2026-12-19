import GapParametricAdjointTranspose.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapParametricAdjointTranspose.Proofs
open GapParametricAdjointTranspose Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let := S.d
  let := S.u
  exact ((S.t.adj S.X).homEquiv S.A S.Y).symm_apply_apply S.f⟩

end GapParametricAdjointTranspose.Proofs
