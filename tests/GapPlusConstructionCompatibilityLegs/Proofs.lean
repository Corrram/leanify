import GapPlusConstructionCompatibilityLegs.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapPlusConstructionCompatibilityLegs.Proofs
open GapPlusConstructionCompatibilityLegs Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.e
  let := S.u
  let := S.v
  let := S.h
  exact S.J.diagramCompIso_hom_ι S.F S.P S.X (Opposite.op S.W) S.i⟩

end GapPlusConstructionCompatibilityLegs.Proofs
