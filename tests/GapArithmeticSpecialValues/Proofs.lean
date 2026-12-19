import GapArithmeticSpecialValues.Article

namespace GapArithmeticSpecialValues.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n,⟨h⟩⟩
  exact ArithmeticFunction.zeta_apply_ne h.ne'⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨n,⟨h⟩⟩
  exact ArithmeticFunction.log_apply⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨n,⟨h⟩⟩
  rw [ArithmeticFunction.coe_zetaUnit]
  simp [ArithmeticFunction.zeta_apply_ne h.ne']⟩

end GapArithmeticSpecialValues.Proofs
