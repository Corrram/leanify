import GapRegularNaturalDenominators.Article

namespace GapRegularNaturalDenominators.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact PNat.equivNonZeroDivisorsNat.symm_apply_apply D⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  exact PNat.equivNonZeroDivisorsNat.apply_symm_apply D⟩

end GapRegularNaturalDenominators.Proofs
