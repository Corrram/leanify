import GapIntegralApproximationSets.Article

namespace GapIntegralApproximationSets.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨a⟩,n,B⟩
  exact ClassGroup.finsetApprox.zero_notMem B AbsoluteValue.absIsAdmissible⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨a⟩,n,B⟩
  exact (ClassGroup.distinctElems B AbsoluteValue.absIsAdmissible).injective⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,⟨a⟩,n,B⟩
  exact ClassGroup.mkMMem_surjective B AbsoluteValue.absIsAdmissible⟩

end GapIntegralApproximationSets.Proofs
