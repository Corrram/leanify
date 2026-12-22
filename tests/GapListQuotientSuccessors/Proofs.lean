import GapListQuotientSuccessors.Article

namespace GapListQuotientSuccessors.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,M,m,a,u,l,x⟩
  exact (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M u l).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,M,m,a,u,l,x⟩
  exact (Submodule.quotOfListConsSMulTopEquivQuotSMulTopOuter M u l).symm_apply_apply x⟩

end GapListQuotientSuccessors.Proofs
