import GapRotatedConeComponents.Article

namespace GapRotatedConeComponents.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ x
  exact congrArg (fun y => (⟨_,_,y⟩ : Leanify.Types.ArrowsOf C)) (CochainComplex.mappingCone.cocycleOfDegreewiseSplit_triangleRotateShortComplexSplitting_v x.2.2.1 x.2.2.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _ x
  simp only [CochainComplex.mappingCone.rotateHomotopyEquiv_comm₃]
  rfl⟩

end GapRotatedConeComponents.Proofs
