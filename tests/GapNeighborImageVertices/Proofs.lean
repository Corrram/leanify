import GapNeighborImageVertices.Article

namespace GapNeighborImageVertices.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,W,G,H,f,x,y⟩
  rfl⟩

end GapNeighborImageVertices.Proofs
