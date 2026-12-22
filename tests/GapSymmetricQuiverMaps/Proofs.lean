import GapSymmetricQuiverMaps.Article

namespace GapSymmetricQuiverMaps.Proofs
open Leanify.Types Quiver

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,W,a,b,F,i,j,e⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V,W,a,b,h,F,i,j,e⟩
  rfl⟩

end GapSymmetricQuiverMaps.Proofs
