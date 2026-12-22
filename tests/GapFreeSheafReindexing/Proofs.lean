import GapFreeSheafReindexing.Article

namespace GapFreeSheafReindexing.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ d
  let := d.a; let := d.b; exact congrArg (fun z => (⟨d,z⟩ : FreeModuleReindexed X)) (SheafOfModules.sectionMap_freeMap_freeSection (R := d.R) d.f d.i)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ d
  let := d.a; let := d.b; exact congrArg (fun z => (⟨d,z⟩ : FreeModuleReindexMap X)) (SheafOfModules.freeFunctor_map (R := d.R) (TypeCat.ofHom d.f))⟩

end GapFreeSheafReindexing.Proofs
