import GapGraphLanguageAdjacency.Article

namespace GapGraphLanguageAdjacency.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨G,x,y⟩
  rfl⟩

end GapGraphLanguageAdjacency.Proofs
