import GapCyclicOrbitCoordinates.Article

namespace GapCyclicOrbitCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨H,g,q,k⟩
  exact Subgroup.quotientEquivSigmaZMod_apply H g q k⟩

end GapCyclicOrbitCoordinates.Proofs
