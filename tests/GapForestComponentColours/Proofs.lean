import GapForestComponentColours.Article

namespace GapForestComponentColours.Proofs
open Leanify.Types SimpleGraph

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,G,h,f,k,v⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V,G,i,j,k,h⟩
  exact h.down.pathGraph3ComplEmbedding.injective⟩

end GapForestComponentColours.Proofs
