import GapColimitModuleMorphisms.Article

namespace GapColimitModuleMorphisms.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ d
  let := d.cof; let := d.small; exact congrArg (fun z => (⟨d,z⟩ : ColimitMorphResult X)) (PresheafOfModules.ModuleColimit.map_apply (M := d.M) (M' := d.N) d.hR d.hM d.hN d.f (U := d.U) d.m)⟩

end GapColimitModuleMorphisms.Proofs
