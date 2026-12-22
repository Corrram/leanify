import GapUniversalConeLifts.Article

namespace GapUniversalConeLifts.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,j,F,G,a,h,k⟩
  exact ((liftsToLimitOfCreates F G a h).validLift).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,j,F,G,a,h,k⟩
  exact ((liftsToColimitOfCreates F G a h).validLift).inv_hom_id⟩

end GapUniversalConeLifts.Proofs
