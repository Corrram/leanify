import GapSplitArrowBiconeLifts.Article

namespace GapSplitArrowBiconeLifts.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,X,Y,f,⟨s⟩,t,h⟩
  exact (isBilimitBinaryBiconeOfIsSplitMonoOfCokernel h).isLimit.lift_self⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,X,Y,f,⟨s⟩,t,h⟩
  exact (isBilimitBinaryBiconeOfIsSplitEpiOfKernel h).isLimit.lift_self⟩

end GapSplitArrowBiconeLifts.Proofs
