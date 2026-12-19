import GapFiberwiseCoconeLegRecovery.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapFiberwiseCoconeLegRecovery.Proofs
open GapFiberwiseCoconeLegRecovery Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let := S.a
  let := S.h
  exact Limits.colimit.ι_desc (Limits.Cocone.whisker (Grothendieck.ι S.F S.X.base) S.B) S.X.fiber⟩

end GapFiberwiseCoconeLegRecovery.Proofs
