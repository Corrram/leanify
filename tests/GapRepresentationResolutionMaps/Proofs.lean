import GapRepresentationResolutionMaps.Article

namespace GapRepresentationResolutionMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,G,g,n,x,y⟩
  exact map_add (Rep.standardComplex.d R G n) x y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,G,g,n,x,y⟩
  exact map_add ((Rep.barComplex.d R G n).hom) x y⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,G,g,n,x⟩
  exact CategoryTheory.Iso.inv_hom_id_apply (Rep.standardComplex.xIso R G n) x⟩

end GapRepresentationResolutionMaps.Proofs
