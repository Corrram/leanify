import GapUnitizedStarMaps.Article

namespace GapUnitizedStarMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ _ A _ _ _ _ x
  exact congrArg (fun z : Unitization R A => z.snd) (Unitization.starMap_inr x.1 x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ _ A _ _ _ _ x
  rfl⟩

end GapUnitizedStarMaps.Proofs
