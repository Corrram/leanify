import GapFocalQuotientRecoveries.Article

namespace GapFocalQuotientRecoveries.Proofs
open Leanify.Types
open Function

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨G,g,p,⟨h⟩,P,⟨i⟩,x⟩
  exact (Subgroup.transferFocal.quotientKerMulEquivQuotientFocalSubroupOf P).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro x
  exact (QuaternionGroup.quaternionGroupZeroEquivDihedralGroupZero).symm_apply_apply x⟩

end GapFocalQuotientRecoveries.Proofs
