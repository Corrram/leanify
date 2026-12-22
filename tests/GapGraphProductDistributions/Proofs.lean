import GapGraphProductDistributions.Article

namespace GapGraphProductDistributions.Proofs
open Leanify.Types SimpleGraph

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,W,T,G,H,K,x⟩
  exact (SimpleGraph.Iso.boxProdSumDistrib G H K).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V,W,T,G,H,K,x⟩
  exact (SimpleGraph.Iso.sumBoxProdDistrib G H K).symm_apply_apply x⟩

end GapGraphProductDistributions.Proofs
