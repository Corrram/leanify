import GapQuotientTensorModels.Article

namespace GapQuotientTensorModels.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,M,m,a,c,x⟩
  exact (QuotSMulTop.equivQuotTensor c M).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,M,m,a,c,x⟩
  exact (QuotSMulTop.equivTensorQuot c M).symm_apply_apply x⟩

end GapQuotientTensorModels.Proofs
