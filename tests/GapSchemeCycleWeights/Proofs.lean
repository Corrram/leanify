import GapSchemeCycleWeights.Article

namespace GapSchemeCycleWeights.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,f,u,v,x,h⟩
  simp [AlgebraicCycle.mapCoeff, h]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,f,u,v,x,h⟩
  simp [AlgebraicCycle.mapCoeff, h]⟩

end GapSchemeCycleWeights.Proofs
