import GapValuationRingOrderEmbeddings.Article

namespace GapValuationRingOrderEmbeddings.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K,k,R,S⟩
  let := k
  exact (ValuationSubring.unitGroupOrderEmbedding (K := K)).le_iff_le⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K,k,R,S⟩
  let := k
  exact (ValuationSubring.nonunitsOrderEmbedding (K := K)).le_iff_le⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨K,k,R,S⟩
  let := k
  exact (ValuationSubring.principalUnitGroupOrderEmbedding (K := K)).le_iff_le⟩

end GapValuationRingOrderEmbeddings.Proofs
