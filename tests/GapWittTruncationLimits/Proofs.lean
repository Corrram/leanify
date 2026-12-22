import GapWittTruncationLimits.Article

namespace GapWittTruncationLimits.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨f,n,z⟩
  exact WittVector.truncate_liftFun n f.property z⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨f,n⟩
  exact WittVector.truncate_comp_lift n f.property⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro f
  exact (WittVector.liftEquiv (p := 2) (S := ℤ) (R := ℤ)).symm_apply_apply f⟩

end GapWittTruncationLimits.Proofs
