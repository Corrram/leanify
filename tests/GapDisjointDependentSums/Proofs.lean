import GapDisjointDependentSums.Article

namespace GapDisjointDependentSums.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,B,F,x⟩
  exact (Equiv.sumSigmaDistrib F).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,F,G,x⟩
  exact (Equiv.sigmaSumDistrib F G).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨F,x⟩
  exact (Equiv.sigmaNatSucc F).symm_apply_apply x⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨n,x⟩
  exact (finSumNatEquiv n).symm_apply_apply x⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro ⟨m,n,x⟩
  exact ((finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m+n))).symm_apply_apply x⟩

end GapDisjointDependentSums.Proofs
