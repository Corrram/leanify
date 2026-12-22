import GapFreeIntertwiningMaps.Article

namespace GapFreeIntertwiningMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,M,m,a,G,g,ρ,x⟩
  exact (Representation.leftRegularMapEquiv ρ).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,M,m,a,G,g,ρ,I,x⟩
  exact (Representation.freeLiftLEquiv ρ I).apply_symm_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,M,m,a,G,g,ρ,I,f,i,z,c⟩
  exact Representation.freeLift_single_single ρ i z c f⟩

end GapFreeIntertwiningMaps.Proofs
