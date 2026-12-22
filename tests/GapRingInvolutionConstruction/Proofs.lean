import GapRingInvolutionConstruction.Article

namespace GapRingInvolutionConstruction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,f,x⟩
  exact (RingInvoClass.toRingInvo f).involution x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,f,⟨h⟩,x⟩
  exact (RingInvo.mk' f h).involution x⟩

end GapRingInvolutionConstruction.Proofs
