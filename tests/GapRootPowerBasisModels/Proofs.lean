import GapRootPowerBasisModels.Article

namespace GapRootPowerBasisModels.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,P,I,x⟩
  exact (PowerBasis.quotientEquivQuotientMinpolyMap P I).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,P,f,⟨h⟩,⟨k⟩,x⟩
  exact (AdjoinRoot.equiv' f P h k).apply_symm_apply x⟩

end GapRootPowerBasisModels.Proofs
