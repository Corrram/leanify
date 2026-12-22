import GapKernelBiconeLifts.Article

namespace GapKernelBiconeLifts.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,X,Y,b,h⟩
  exact (b.isBilimitOfKernelInl h).isLimit.lift_self⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,X,Y,b,h⟩
  exact (b.isBilimitOfKernelInr h).isLimit.lift_self⟩

end GapKernelBiconeLifts.Proofs
