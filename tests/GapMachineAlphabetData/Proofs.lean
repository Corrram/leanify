import GapMachineAlphabetData.Article

namespace GapMachineAlphabetData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro s
  cases s <;> rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro s
  cases s <;> simp⟩

end GapMachineAlphabetData.Proofs
