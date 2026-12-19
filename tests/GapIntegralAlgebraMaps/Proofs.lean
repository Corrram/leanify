import GapIntegralAlgebraMaps.Article

namespace GapIntegralAlgebraMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,K,k,u,v,f,x⟩
  exact (NumberField.RingOfIntegers.mapAlgEquiv f).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,K,k,u,v,f,x⟩
  rfl⟩

end GapIntegralAlgebraMaps.Proofs
