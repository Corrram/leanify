import GapFreeRepresentationCoordinates.Article

namespace GapFreeRepresentationCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,G,g,x⟩
  exact (Representation.ofMulActionSelfAsModuleEquiv (k := R) (G := G)).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,G,g,I,x⟩
  exact (Representation.finsuppLEquivFreeAsModule R G I).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,G,g,I,x⟩
  exact ((Representation.freeAsModuleBasis R G I).repr).symm_apply_apply x⟩

end GapFreeRepresentationCoordinates.Proofs
