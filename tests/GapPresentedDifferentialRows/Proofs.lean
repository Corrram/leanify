import GapPresentedDifferentialRows.Article

namespace GapPresentedDifferentialRows.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ M _ _ x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ M _ _ x
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ M _ _ x
  exact congrArg (fun z => (⟨x.1,z⟩ : CotangentRelationClass R M)) (Algebra.Presentation.differentials.hom₁_single x.1.2.2 x.2)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ M _ _ x
  rfl⟩

end GapPresentedDifferentialRows.Proofs
