import GapRepresentationResolutionAugmentations.Article

namespace GapRepresentationResolutionAugmentations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,G,g,x,y⟩
  exact map_add ((Rep.standardComplex.ε R G).hom) x y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,G,g,x,y⟩
  exact map_add (((Rep.standardResolution R G).π.f 0).hom) x y⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,G,g,x,y⟩
  exact map_add (((Rep.barResolution R G).π.f 0).hom) x y⟩

end GapRepresentationResolutionAugmentations.Proofs
