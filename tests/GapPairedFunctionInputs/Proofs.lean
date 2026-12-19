import GapPairedFunctionInputs.Article

namespace GapPairedFunctionInputs.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,B,C,f,x,y⟩
  rfl⟩

end GapPairedFunctionInputs.Proofs
