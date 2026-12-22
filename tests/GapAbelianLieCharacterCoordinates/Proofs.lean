import GapAbelianLieCharacterCoordinates.Article

namespace GapAbelianLieCharacterCoordinates.Proofs
open Leanify.Types
open LieAlgebra

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,L,l,a,⟨i⟩,x⟩
  exact (LieAlgebra.lieCharacterEquivLinearDual (R := R) (L := L)).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,L,l,a,K,k,b,x⟩
  exact (LieAlgebra.SemiDirectSum.prod_iso R K L).apply_symm_apply x⟩

end GapAbelianLieCharacterCoordinates.Proofs
