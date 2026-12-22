import GapAlternatingShearMaps.Article

namespace GapAlternatingShearMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ D
  exact congrArg (fun y => (⟨D,y⟩ : ModuleAlternatingResult R)) (ModuleCat.exteriorPower.desc_mk (D.2.2.2.2.1.postcomp D.2.2.2.2.2.1) D.2.2.2.2.2.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ D
  rfl⟩

end GapAlternatingShearMaps.Proofs
