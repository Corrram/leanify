import GapBundledUniformizerValues.Article

namespace GapBundledUniformizerValues.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,G,g,v,⟨d⟩,x,h⟩
  rfl⟩

end GapBundledUniformizerValues.Proofs
