import GapOreLocalizationComparisons.Article

namespace GapOreLocalizationComparisons.Proofs
open Leanify.Types
open Function

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,x⟩
  exact (OreLocalization.equivMonoidLocalization R S).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,x,y⟩
  exact map_mul _ x y⟩

end GapOreLocalizationComparisons.Proofs
