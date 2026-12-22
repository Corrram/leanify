import GapModuleColimitExtensions.Article

namespace GapModuleColimitExtensions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ x
  rcases x with ⟨d,f⟩
  let := d.cof; let := d.small; exact congrArg (fun z => (⟨d,z⟩ : ModuleColimitLinearMap X)) ((PresheafOfModules.ModuleColimit.homEquiv (M := d.M) (N := d.N) d.hR d.hM).symm_apply_apply f)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ x
  rcases x with ⟨d,f⟩
  let := d.cof; let := d.small; exact congrArg (fun z => (⟨d,z⟩ : ModuleColimitConeMap X)) ((PresheafOfModules.ModuleColimit.homEquiv (M := d.M) (N := d.N) d.hR d.hM).apply_symm_apply f)⟩

end GapModuleColimitExtensions.Proofs
