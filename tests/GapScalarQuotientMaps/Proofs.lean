import GapScalarQuotientMaps.Article

namespace GapScalarQuotientMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,M,m,a,N,n,b,u,f,x⟩
  exact (QuotSMulTop.congr u f).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,M,m,a,N,n,b,u,f,x,y⟩
  exact map_add (QuotSMulTop.map u f) x y⟩

end GapScalarQuotientMaps.Proofs
