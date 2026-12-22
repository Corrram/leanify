import GapSetDecompositionBijections.Article

namespace GapSetDecompositionBijections.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  classical
  rintro ⟨A,s,x⟩
  exact (Equiv.Set.sumCompl s).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  classical
  rintro ⟨A,p,x⟩
  exact (Equiv.sumCompl p).apply_symm_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  classical
  rintro ⟨A,s,t,x⟩
  exact (Equiv.Set.unionSumInter s t).symm_apply_apply x⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  classical
  rintro ⟨A,s,t,h,x⟩
  exact (Equiv.Set.union h.down).symm_apply_apply x⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  classical
  rintro ⟨A,s,t,h,x⟩
  exact (Equiv.Set.sumDiffSubset h.down).apply_symm_apply x⟩

end GapSetDecompositionBijections.Proofs
