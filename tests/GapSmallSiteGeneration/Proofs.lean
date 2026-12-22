import GapSmallSiteGeneration.Article

namespace GapSmallSiteGeneration.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X
  have : MorphismProperty.IsStableUnderComposition (@AlgebraicGeometry.Etale.{0}) := (inferInstance : MorphismProperty.IsMultiplicative (@AlgebraicGeometry.Etale.{0} : MorphismProperty Scheme.{0})).toIsStableUnderComposition
  exact Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology X (P := @AlgebraicGeometry.Etale.{0}) (Q := @AlgebraicGeometry.Etale.{0}) le_rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro X
  exact Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology X le_rfl⟩

end GapSmallSiteGeneration.Proofs
