import GapDedekindQuotientComparisons.Article

namespace GapDedekindQuotientComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨d⟩,K,k,a,⟨b⟩,I,J,L,M,h,u,v,c,e,x⟩
  exact (FractionalIdeal.quotientEquiv I J L M h.down u.down v.down c.down e.down).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨d⟩,n,P,e,h,x⟩
  exact (IsDedekindDomain.HeightOneSpectrum.quotientEquivPiOfProdEq _ P e h.down rfl).symm_apply_apply x⟩

end GapDedekindQuotientComparisons.Proofs
