import GapModuleSheafificationMaps.Article

namespace GapModuleSheafificationMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ x
  rcases x with ⟨d,f⟩
  let := d.ai; let := d.asu; let := d.pi; let := d.ps; let := d.w
  exact congrArg (fun z => (⟨d,z⟩ : ModuleExtensionBefore X)) ((PresheafOfModules.sheafifyHomEquiv (F := d.N) (R := d.R) (M₀ := d.M) (A := d.A) d.α d.φ).apply_symm_apply f)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ f
  rfl⟩

end GapModuleSheafificationMaps.Proofs
