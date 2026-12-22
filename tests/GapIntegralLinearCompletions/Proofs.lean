import GapIntegralLinearCompletions.Article

namespace GapIntegralLinearCompletions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ x
  exact congrArg (fun y => (⟨_,_,y⟩ : Leanify.Types.ArrowsOf C)) ((CategoryTheory.Free.lift_map_single ℤ x.1 x.2.2.2 1).trans (one_smul ℤ _))⟩

end GapIntegralLinearCompletions.Proofs
