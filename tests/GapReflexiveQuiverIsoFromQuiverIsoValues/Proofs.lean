import GapReflexiveQuiverIsoFromQuiverIsoValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapReflexiveQuiverIsoFromQuiverIsoValues.Proofs
open GapReflexiveQuiverIsoFromQuiverIsoValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro S
  let := S.a
  let := S.b
  exact (ReflQuiv.isoOfQuivIso (V := S.V) (W := S.W) S.e S.u).hom_inv_id⟩

end GapReflexiveQuiverIsoFromQuiverIsoValues.Proofs
