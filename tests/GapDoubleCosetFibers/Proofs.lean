import GapDoubleCosetFibers.Article

namespace GapDoubleCosetFibers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ x
  exact Set.ext (DoubleCoset.mem_quotToDoubleCoset_iff x.2.2)⟩

end GapDoubleCosetFibers.Proofs
