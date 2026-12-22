import GapFactoredGroupActions.Article

namespace GapFactoredGroupActions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,M,m,a,G,g,ρ,H,⟨h⟩,⟨k⟩,z,x⟩
  exact ρ.ofQuotient_coe_apply H z x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,M,m,a,G,g,u,⟨h⟩,x⟩
  exact DFunLike.congr_fun (map_one (Representation.ofModule' (k := R) (G := G) M)) x⟩

end GapFactoredGroupActions.Proofs
