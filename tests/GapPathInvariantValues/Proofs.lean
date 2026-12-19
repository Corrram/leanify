import GapPathInvariantValues.Article

namespace GapPathInvariantValues.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,G,f,⟨h⟩,x⟩
  rfl⟩

end GapPathInvariantValues.Proofs
