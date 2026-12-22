import GapPullbackConeOppositeEquivalences.Article

namespace GapPullbackConeOppositeEquivalences.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits Opposite

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,Y,Z,f,g,x⟩
  exact (PullbackCone.opUnopIso x).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,Y,Z,f,g,s,x⟩
  exact (PullbackCone.isLimitEquivIsColimitOp s).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,X,Y,Z,f,g,x⟩
  exact (PullbackCone.unopOpIso x).hom_inv_id⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨C,c,X,Y,Z,f,g,s,x⟩
  exact (PullbackCone.isLimitEquivIsColimitUnop s).symm_apply_apply x⟩

end GapPullbackConeOppositeEquivalences.Proofs
