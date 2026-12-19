import GapCreatingConeLifts.Article

namespace GapCreatingConeLifts.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,j,F,G,a,h,k⟩
  exact ((CreatesLimit.lifts a h).validLift).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,j,F,G,a,h,k⟩
  exact ((CreatesColimit.lifts a h).validLift).inv_hom_id⟩

end GapCreatingConeLifts.Proofs
