import GapOppositeEndomorphismCoordinates.Article

namespace GapOppositeEndomorphismCoordinates.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,G,x⟩
  exact (Preadditive.homSelfLinearEquivEndMulOpposite G).symm_apply_apply x⟩

end GapOppositeEndomorphismCoordinates.Proofs
