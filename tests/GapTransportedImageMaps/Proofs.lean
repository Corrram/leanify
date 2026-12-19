import GapTransportedImageMaps.Article

namespace GapTransportedImageMaps.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,⟨t⟩,f,g,x⟩
  exact (HasImageMap.imageMap x).map_ι⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,⟨t⟩,f,g,x,F,H,a,⟨h⟩⟩
  exact (ImageMap.transport x F H.isImage h).map_ι⟩

end GapTransportedImageMaps.Proofs
