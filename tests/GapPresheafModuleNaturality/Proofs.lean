import GapPresheafModuleNaturality.Article

namespace GapPresheafModuleNaturality.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ d
  exact congrArg (fun z => (⟨d,z⟩ : ModuleRestrictionOutput X)) (PresheafOfModulesOfCommRing.naturality_apply (R := d.R) (M₁ := d.M) (M₂ := d.N) d.f d.g d.m)⟩

end GapPresheafModuleNaturality.Proofs
