import GapLocalisedBraidingComponents.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapLocalisedBraidingComponents.Proofs
open GapLocalisedBraidingComponents Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.m
  let := S.b
  let := S.w
  let := S.h
  exact Localization.Monoidal.braidingNatIso_hom_app S.L S.W S.e S.X S.Y⟩

end GapLocalisedBraidingComponents.Proofs
