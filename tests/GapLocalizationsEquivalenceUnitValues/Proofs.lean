import GapLocalizationsEquivalenceUnitValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapLocalizationsEquivalenceUnitValues.Proofs
open GapLocalizationsEquivalenceUnitValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.e
  let := S.h
  let := S.a
  let := S.b
  let := S.u
  let := S.v
  exact (Localization.equivalence S.L S.W S.M S.V S.G S.P S.F S.Q S.α S.β).unitIso.hom_inv_id⟩

end GapLocalizationsEquivalenceUnitValues.Proofs
