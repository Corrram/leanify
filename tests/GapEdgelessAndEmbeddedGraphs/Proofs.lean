import GapEdgelessAndEmbeddedGraphs.Article

namespace GapEdgelessAndEmbeddedGraphs.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,E,s⟩
  exact ⟨rfl,rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V,W,G,H,f,h⟩
  intro x
  rfl⟩

end GapEdgelessAndEmbeddedGraphs.Proofs
