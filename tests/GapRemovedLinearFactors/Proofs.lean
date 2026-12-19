import GapRemovedLinearFactors.Article

namespace GapRemovedLinearFactors.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ x
  exact congrArg (fun m : ℕ => (m : ℝ)) (Polynomial.natDegree_removeFactor x.val)⟩

end GapRemovedLinearFactors.Proofs
