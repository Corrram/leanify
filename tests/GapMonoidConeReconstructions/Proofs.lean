import GapMonoidConeReconstructions.Article

namespace GapMonoidConeReconstructions.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,m,J,v,F,t,h⟩
  exact (Mon.limitConeIsLimit F t h).lift_self⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,m,J,v,F,t,h⟩
  exact ((Mon.limitConeLiftsToLimit F t h).validLift).hom_inv_id⟩

end GapMonoidConeReconstructions.Proofs
