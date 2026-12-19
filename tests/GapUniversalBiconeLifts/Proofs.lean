import GapUniversalBiconeLifts.Article

namespace GapUniversalBiconeLifts.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,X,Y,b,h⟩
  exact (isBinaryBilimitOfIsLimit b h).isLimit.lift_self⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,X,Y,b,h⟩
  exact (isBinaryBilimitOfIsColimit b h).isLimit.lift_self⟩

end GapUniversalBiconeLifts.Proofs
