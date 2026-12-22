import GapNaturalityPropertyComposites.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapNaturalityPropertyComposites.Proofs
open GapNaturalityPropertyComposites Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  exact (MorphismProperty.naturalityProperty (F₁ := S.F) (F₂ := S.G) S.p).comp_mem S.f S.g S.h S.k⟩

end GapNaturalityPropertyComposites.Proofs
