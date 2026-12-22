import GapPowerBasisRecognition.Article

namespace GapPowerBasisRecognition.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,n,B,x,e,⟨h⟩⟩
  rfl⟩

end GapPowerBasisRecognition.Proofs
