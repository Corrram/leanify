import GapGroupNormComponents.Article

namespace GapGroupNormComponents.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,G,g,A,d,x⟩
  rfl⟩

end GapGroupNormComponents.Proofs
