import GapMixedNormProducts.Article

namespace GapMixedNormProducts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨a⟩,⟨x,hx⟩,y,hy⟩
  exact NumberField.mixedEmbedding.logMap_mul hx hy⟩

end GapMixedNormProducts.Proofs
