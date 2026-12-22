import GapDerivedUnitComponents.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDerivedUnitComponents.Proofs
open GapDerivedUnitComponents Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.c
  let := S.d
  let := S.e
  let := S.w
  let := S.h
  exact S.t.derivedη_fac_app S.W S.a S.b S.X⟩

end GapDerivedUnitComponents.Proofs
