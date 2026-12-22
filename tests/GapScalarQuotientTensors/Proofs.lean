import GapScalarQuotientTensors.Article

namespace GapScalarQuotientTensors.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,M,m,a,N,n,b,u,x⟩
  exact (QuotSMulTop.tensorQuotSMulTopEquivQuotSMulTop u M N).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,M,m,a,N,n,b,u,x⟩
  exact (QuotSMulTop.quotSMulTopTensorEquivQuotSMulTop u N M).apply_symm_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,M,m,a,S,s,b,u,x⟩
  exact (QuotSMulTop.algebraMapTensorEquivTensorQuotSMulTop u M S).apply_symm_apply x⟩

end GapScalarQuotientTensors.Proofs
