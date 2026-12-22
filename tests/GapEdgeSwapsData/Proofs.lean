import GapEdgeSwapsData.Article

namespace GapEdgeSwapsData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X ⟨G, c⟩
  simp⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X p
  rfl⟩

end GapEdgeSwapsData.Proofs
