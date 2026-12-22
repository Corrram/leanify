import GapWeightedConeIdentities.Article

namespace GapWeightedConeIdentities.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,j,F,k⟩
  exact IsLimit.lift_self _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,j,F,⟨h⟩⟩
  exact (F.weightedLimFlipObjIso').hom_inv_id⟩

end GapWeightedConeIdentities.Proofs
