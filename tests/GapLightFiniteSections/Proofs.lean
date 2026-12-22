import GapLightFiniteSections.Article

namespace GapLightFiniteSections.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  exact LightFiniteSectionEquiv.symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro x
  exact LightFiniteProductEquiv.symm_apply_apply x⟩

end GapLightFiniteSections.Proofs
