import GapAffineTargetPropertiesData.Article

namespace GapAffineTargetPropertiesData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro P
  apply AlgebraicGeometry.AffineTargetMorphismProperty.ext
  intro X Y f h
  exact AlgebraicGeometry.AffineTargetMorphismProperty.toProperty_apply P f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro P
  apply AlgebraicGeometry.AffineTargetMorphismProperty.ext
  intro X Y f h
  exact not_not⟩

end GapAffineTargetPropertiesData.Proofs
