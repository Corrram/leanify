import GapSheafMayerVietorisSequenceValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSheafMayerVietorisSequenceValues.Proofs
open GapSheafMayerVietorisSequenceValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.h
  let := S.a
  let := S.t
  exact (S.V.sequenceIso S.F S.n (S.n + 1) rfl).hom_inv_id⟩

end GapSheafMayerVietorisSequenceValues.Proofs
