import GapLightModulePoints.Article

namespace GapLightModulePoints.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,B,S,f⟩
  exact Equiv.apply_symm_apply _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,B,f⟩
  exact Equiv.symm_apply_apply _ _⟩

end GapLightModulePoints.Proofs
