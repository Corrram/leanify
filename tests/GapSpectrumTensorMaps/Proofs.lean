import GapSpectrumTensorMaps.Article

namespace GapSpectrumTensorMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,T,t,b⟩
  exact PrimeSpectrum.continuous_tensorProductTo R S T⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,x,y,h,z⟩
  exact IsLocalization.lift_eq _ _⟩

end GapSpectrumTensorMaps.Proofs
