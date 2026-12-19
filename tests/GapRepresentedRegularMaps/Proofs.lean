import GapRepresentedRegularMaps.Article

namespace GapRepresentedRegularMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,G,g,A,x⟩
  exact (Rep.leftRegularHomEquiv A).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,G,g,A,x,z,c⟩
  exact Rep.leftRegularHom_hom_single z x c⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,G,g,A,I,f,i,z,c⟩
  exact Representation.freeLift_single_single A.ρ i z c f⟩

end GapRepresentedRegularMaps.Proofs
