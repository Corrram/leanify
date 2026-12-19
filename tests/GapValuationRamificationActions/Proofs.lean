import GapValuationRamificationActions.Article

namespace GapValuationRamificationActions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K,k,L,l,a,A,g,x⟩
  exact (A.subMulAction K).smul_mem g x.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K,k,L,l,a,A,g,x⟩
  exact DFunLike.congr_fun (show MulSemiringAction.toRingAut (A.decompositionSubgroup K) (IsLocalRing.ResidueField A) g.val = 1 from g.property) x⟩

end GapValuationRamificationActions.Proofs
