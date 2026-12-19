import GapLightSiteFreeModules.Article

namespace GapLightSiteFreeModules.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro S
  exact Iso.hom_inv_id _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro S
  exact Iso.inv_hom_id _⟩

end GapLightSiteFreeModules.Proofs
