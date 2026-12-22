import GapMulExtensionCoordinates.Article

namespace GapMulExtensionCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ N _ s x _
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ N _ s x _
  rfl⟩

end GapMulExtensionCoordinates.Proofs
