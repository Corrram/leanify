import GapErasedRayData.Article

namespace GapErasedRayData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X L
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X L
  exact Turing.ListBlank.tail_cons none L⟩

end GapErasedRayData.Proofs
