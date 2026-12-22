import GapMonicRootCoordinates.Article

namespace GapMonicRootCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,f,h,x⟩
  exact ((IsAdjoinRootMonic.basis h).repr).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,f,h,x,y⟩
  exact map_add (IsAdjoinRootMonic.modByMonicHom h) x y⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,S,s,a,f,h,x,y⟩
  exact map_add (IsAdjoinRootMonic.liftPolyₗ h (LinearMap.id : Polynomial R →ₗ[R] Polynomial R)) x y⟩

end GapMonicRootCoordinates.Proofs
