import GapUnblockJB927.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB927.Proofs
open GapUnblockJB927 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact SSet.Truncated.liftOfStrictSegal.spineEquiv_f₂_arrow_zero z.u z.v z.d₁ z.d₀ z.h z.x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact SSet.Truncated.liftOfStrictSegal.spineEquiv_f₂_arrow_one z.u z.v z.d₁ z.d₀ z.h z.x⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  exact SSet.Truncated.liftOfStrictSegal.hδ'₁ z.u z.v z.d₁ z.d₀ z.comp z.h z.x⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro z
  exact SSet.Truncated.liftOfStrictSegal.naturalityProperty_eq_top z.u z.v z.d₁ z.d₀ z.comp z.deg z.h⟩

end GapUnblockJB927.Proofs
