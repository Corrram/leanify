import GapSurjectiveOrderMaps.Article

namespace GapSurjectiveOrderMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  exact OrderOntoEquiv.symm_apply_apply x⟩

end GapSurjectiveOrderMaps.Proofs
