import GapPrimeCharacteristicPolynomialMaps.Article

namespace GapPrimeCharacteristicPolynomialMaps.Proofs
open Leanify.Types
open Polynomial FirstOrder FirstOrder.Language FirstOrder.Field FirstOrder.Ring FirstOrder.Language.BoundedFormula

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n,m,⟨p,h⟩,φ,s⟩
  exact FirstOrder.ACF_models_genericPolyMapSurjOnOfInjOn_of_prime h φ s⟩

end GapPrimeCharacteristicPolynomialMaps.Proofs
