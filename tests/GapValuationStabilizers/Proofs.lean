import GapValuationStabilizers.Article

namespace GapValuationStabilizers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K,k,L,l,a,R,g,x⟩
  let := k
  let := l
  let := a
  exact (R.subMulAction K).smul_mem g x.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K,k,L,l,a,R,g,x⟩
  let := k
  let := l
  let := a
  exact DFunLike.congr_fun (show MulSemiringAction.toRingAut (R.decompositionSubgroup K) (IsLocalRing.ResidueField R) g.val = 1 from g.property) x⟩

end GapValuationStabilizers.Proofs
