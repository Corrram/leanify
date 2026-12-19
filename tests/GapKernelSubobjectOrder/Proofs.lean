import GapKernelSubobjectOrder.Article

namespace GapKernelSubobjectOrder.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,z,X,⟨h⟩,P,Q⟩
  intro hp
  exact (kernelOrderHom X).monotone hp⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,z,X,⟨h⟩,P,Q⟩
  intro hp
  exact (cokernelOrderHom X).monotone hp⟩

end GapKernelSubobjectOrder.Proofs
