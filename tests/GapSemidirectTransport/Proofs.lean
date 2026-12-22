import GapSemidirectTransport.Article

namespace GapSemidirectTransport.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro N _ G _ x d _
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro N _ G _ x d _
  rfl⟩

end GapSemidirectTransport.Proofs
