import GapPlacedTileSupports.Article

namespace GapPlacedTileSupports.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨G,g,X,a,I,P,t⟩
  let := g
  let := a
  exact DiscreteTiling.PlacedTile.coe_nonempty_iff (pt := t)⟩

end GapPlacedTileSupports.Proofs
