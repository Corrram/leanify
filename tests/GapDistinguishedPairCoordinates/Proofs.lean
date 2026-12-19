import GapDistinguishedPairCoordinates.Article

namespace GapDistinguishedPairCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,a,b,h⟩
  rfl⟩

end GapDistinguishedPairCoordinates.Proofs
