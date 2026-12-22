import GapPointedAtlasData.Article

namespace GapPointedAtlasData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro A
  exact A.1.2.covers A.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro A
  rfl⟩

end GapPointedAtlasData.Proofs
