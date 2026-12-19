import GapResidueFieldMapTests.Article

namespace GapResidueFieldMapTests.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,⟨u⟩,⟨v⟩,f,⟨h⟩,x⟩
  exact IsLocalRing.ResidueField.map_residue f x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,⟨u⟩,f,⟨h⟩,x⟩
  exact IsLocalRing.ResidueField.lift_residue_apply f x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,S,s,⟨u⟩,⟨v⟩,f,x⟩
  exact (IsLocalRing.ResidueField.mapEquiv f).symm_apply_apply x⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R,r,⟨u⟩,f,g⟩
  exact map_mul IsLocalRing.ResidueField.mapAut f g⟩

end GapResidueFieldMapTests.Proofs
