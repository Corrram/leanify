import GapScalarAndMatrixActions.Article

namespace GapScalarAndMatrixActions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,h,⟨z⟩⟩
  let := h
  let := z
  exact (Rat.castHom R).injective⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,B,I,J,h,i,m,n,f,X⟩
  intro u v
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,B,h,i,f,g⟩
  intro x
  rfl⟩

end GapScalarAndMatrixActions.Proofs
