import GapQuadraticGeneratorChanges.Article

namespace GapQuadraticGeneratorChanges.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ x
  exact congrArg (fun z => (⟨x.1,x.2.1,z⟩ : QuadraticElementData R)) (QuadraticAlgebra.changeGenerator_omega x.1 x.2.1 x.2.2.1 x.2.2.2 rfl rfl)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ x
  rfl⟩

end GapQuadraticGeneratorChanges.Proofs
