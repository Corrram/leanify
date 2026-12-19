import GapPicardModuleRepresentatives.Article

namespace GapPicardModuleRepresentatives.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,M,m,a,⟨h⟩,x⟩
  exact (CommRing.Pic.mk.linearEquiv R M).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,⟨h⟩,I,x⟩
  exact (Submodule.unitsToPicEquiv I).apply_symm_apply x⟩

end GapPicardModuleRepresentatives.Proofs
