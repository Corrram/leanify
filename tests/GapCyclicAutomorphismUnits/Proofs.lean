import GapCyclicAutomorphismUnits.Article

namespace GapCyclicAutomorphismUnits.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ _ x
  exact map_mul (IsCyclic.mulAutMulEquiv G) x.1 x.2⟩

end GapCyclicAutomorphismUnits.Proofs
