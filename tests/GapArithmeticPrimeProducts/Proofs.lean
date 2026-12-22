import GapArithmeticPrimeProducts.Article

namespace GapArithmeticPrimeProducts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨f,n,⟨h⟩⟩
  exact ArithmeticFunction.prodPrimeFactors_apply h.ne'⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨k,n,⟨h⟩⟩
  simp [ArithmeticFunction.pow_apply,h.ne']⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨f,k,q,⟨h⟩⟩
  exact ArithmeticFunction.ofPowerSeries_apply_pow h f k⟩

end GapArithmeticPrimeProducts.Proofs
