import GapInterchangeLegs.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapInterchangeLegs.Proofs
open GapInterchangeLegs Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let := S.l
  let := S.k
  let := S.h
  exact CategoryTheory.Limits.ι_colimitLimitIso_limit_π S.F S.a S.b⟩

end GapInterchangeLegs.Proofs
