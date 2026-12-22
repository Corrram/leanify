import GapTapeSimulationData.Article

namespace GapTapeSimulationData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨Γ,Λ,m,⟨q,t⟩⟩ y rfl
  rfl⟩

end GapTapeSimulationData.Proofs
