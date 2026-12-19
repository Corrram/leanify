import GapExteriorPowerFunctorValues.Article

namespace GapExteriorPowerFunctorValues.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ D
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ D
  exact congrArg (fun y => (⟨D,y⟩ : CategoricalWedgeResult R)) (ModuleCat.exteriorPower.map_mk D.2.2.2.1 D.2.2.2.2)⟩

end GapExteriorPowerFunctorValues.Proofs
