import GapOreLocalizationNeutralActions.Article

namespace GapOreLocalizationNeutralActions.Proofs
open Leanify.Types
open Function

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,x⟩
  exact zero_vadd R x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,x⟩
  exact zero_mul x⟩

end GapOreLocalizationNeutralActions.Proofs
