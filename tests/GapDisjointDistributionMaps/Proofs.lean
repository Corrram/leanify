import GapDisjointDistributionMaps.Article

namespace GapDisjointDistributionMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,B,C,x⟩
  exact (Equiv.sumProdDistrib A B C).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,B,C,x⟩
  exact (Equiv.prodSumDistrib A B C).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,B,C,x⟩
  exact (Equiv.sumArrowEquivProdArrow A B C).symm_apply_apply x⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨A,B,F,x⟩
  exact (Equiv.sumPiEquivProdPi F).symm_apply_apply x⟩

end GapDisjointDistributionMaps.Proofs
