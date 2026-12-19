import GapLocalizationCompositionReduction.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapLocalizationCompositionReduction.Proofs
open GapLocalizationCompositionReduction Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  exact CategoryTheory.Quotient.sound _ (@Localization.Construction.relations.comp C _ S.W _ _ _ S.f S.g)⟩

end GapLocalizationCompositionReduction.Proofs
