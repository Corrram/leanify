import GapBottomPairMaps.Article

namespace GapBottomPairMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X, Y, Z, f, x, y⟩
  rfl⟩

end GapBottomPairMaps.Proofs
