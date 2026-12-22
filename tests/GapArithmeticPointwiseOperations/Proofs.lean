import GapArithmeticPointwiseOperations.Article

namespace GapArithmeticPointwiseOperations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨f,g,n⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨f,n,k,⟨h⟩⟩
  exact ArithmeticFunction.ppow_apply h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨f,g,n,⟨h⟩⟩
  rfl⟩

end GapArithmeticPointwiseOperations.Proofs
