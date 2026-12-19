import GapAdicCompatibleLifts.Article

namespace GapAdicCompatibleLifts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,I,f,h,n,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,I,f,h,n,x⟩
  exact AdicCompletion.evalₐ_liftRingHom I f h.down n x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,I,f,h,n,x⟩
  exact AdicCompletion.evalₐ_liftAlgHom I f h.down n x⟩

end GapAdicCompatibleLifts.Proofs
