import GapMachineTransitionData.Article

namespace GapMachineTransitionData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro e i c ⟨rfl,rfl⟩
  rfl⟩

end GapMachineTransitionData.Proofs
