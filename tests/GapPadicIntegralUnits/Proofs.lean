import GapPadicIntegralUnits.Article

namespace GapPadicIntegralUnits.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨p,⟨h⟩,x,⟨k⟩⟩
  exact PadicInt.unitCoeff_spec k⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨p,⟨h⟩,x,⟨k⟩⟩
  exact PadicInt.mkUnits_eq k⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨p,⟨h⟩,x,⟨k⟩⟩
  exact PadicInt.mul_inv k⟩

end GapPadicIntegralUnits.Proofs
