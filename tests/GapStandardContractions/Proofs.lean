import GapStandardContractions.Article

namespace GapStandardContractions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, G⟩
  exact ⟨(Rep.standardComplex.forget₂ToModuleCatHomotopyEquiv R G).homotopyHomInvId⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, G⟩
  exact ⟨(Rep.standardComplex.forget₂ToModuleCatHomotopyEquiv R G).homotopyInvHomId⟩⟩

end GapStandardContractions.Proofs
