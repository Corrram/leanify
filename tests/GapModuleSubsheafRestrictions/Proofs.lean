import GapModuleSubsheafRestrictions.Article

namespace GapModuleSubsheafRestrictions.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,R,M,N⟩
  exact N.toSheafOfModules.isSheaf⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,R,S,f,M,N,⟨h⟩,⟨k⟩,x⟩
  exact (PresheafOfModules.restrictHomEquivOfIsLocallySurjective (M₁ := M) f k).symm_apply_apply x⟩

end GapModuleSubsheafRestrictions.Proofs
