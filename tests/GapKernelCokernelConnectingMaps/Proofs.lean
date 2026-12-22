import GapKernelCokernelConnectingMaps.Article

namespace GapKernelCokernelConnectingMaps.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,X,Y,Z,f,g⟩
  exact kernelCokernelCompSequence.δ_fac f g⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,X,Y,Z,f,g⟩
  infer_instance⟩

end GapKernelCokernelConnectingMaps.Proofs
