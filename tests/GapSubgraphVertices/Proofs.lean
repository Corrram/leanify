import GapSubgraphVertices.Article

namespace GapSubgraphVertices.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, G, H, v, hv⟩
  rfl⟩

end GapSubgraphVertices.Proofs
