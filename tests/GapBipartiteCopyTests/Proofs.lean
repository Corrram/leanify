import GapBipartiteCopyTests.Article

namespace GapBipartiteCopyTests.Proofs
open Leanify.Types SimpleGraph

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,G,s,t,h⟩
  exact (SimpleGraph.Copy.completeBipartiteGraph (α := Fin s.card) (β := Fin t.card) s t (Fintype.card_fin _).symm (Fintype.card_fin _).symm h.down).injective⟩

end GapBipartiteCopyTests.Proofs
