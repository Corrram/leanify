import GapUnitLatticeCoordinates.Article

namespace GapUnitLatticeCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨a⟩,x⟩
  let intMod : Module ℤ (Additive ((NumberField.RingOfIntegers R)ˣ ⧸ NumberField.Units.torsion R)) := AddCommGroup.toIntModule (Additive ((NumberField.RingOfIntegers R)ˣ ⧸ NumberField.Units.torsion R))
  exact ((NumberField.Units.basisModTorsion R).repr).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨a⟩,x⟩
  exact ((NumberField.Units.basisUnitLattice R).repr).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,⟨a⟩,x⟩
  exact ((NumberField.Units.logEmbeddingEquiv R)).symm_apply_apply x⟩

end GapUnitLatticeCoordinates.Proofs
