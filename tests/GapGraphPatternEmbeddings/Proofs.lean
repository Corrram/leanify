import GapGraphPatternEmbeddings.Article

namespace GapGraphPatternEmbeddings.Proofs
open Leanify.Types SimpleGraph

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n,h,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V,G,n,h⟩
  exact (topEmbeddingOfNotCliqueFree h.down).injective⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V,G,h⟩
  exact (pathGraph3ComplEmbeddingOf h.down).injective⟩

end GapGraphPatternEmbeddings.Proofs
