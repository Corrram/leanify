import GapInducedRepresentationMaps.Article

namespace GapInducedRepresentationMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,G,g,H,h,φ,A,z,x,y⟩
  exact map_add (Representation.IndV.mk φ A.ρ z) x y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,G,g,H,h,φ,A,B,f,x,y⟩
  exact map_add ((Rep.indMap φ f).hom) x y⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,G,g,H,h,φ,A,B,x⟩
  exact (Rep.indResHomEquiv φ A B).symm_apply_apply x⟩

end GapInducedRepresentationMaps.Proofs
