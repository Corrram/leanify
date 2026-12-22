import GapInvariantRepresentationMaps.Article

namespace GapInvariantRepresentationMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,M,m,a,G,g,ρ,W,⟨h⟩,z,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,M,m,a,G,g,ρ,W,⟨h⟩,z,x⟩
  rfl⟩

end GapInvariantRepresentationMaps.Proofs
