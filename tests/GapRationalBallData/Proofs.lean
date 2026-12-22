import GapRationalBallData.Article

namespace GapRationalBallData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro B
  exact_mod_cast Nat.pos_of_ne_zero (BallCenterDen B).property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro B
  exact_mod_cast Nat.pos_of_ne_zero (BallRadiusDen B).property⟩

end GapRationalBallData.Proofs
