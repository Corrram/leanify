import GapAdditiveTransversalDifferences.Article

namespace GapAdditiveTransversalDifferences.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ x
  let _ := x.1.2
  exact congrArg (fun z : ℤ => (z : ℝ)) (AddSubgroup.leftTransversals.diff_add_diff x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)⟩

end GapAdditiveTransversalDifferences.Proofs
