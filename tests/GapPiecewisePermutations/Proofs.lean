import GapPiecewisePermutations.Article

namespace GapPiecewisePermutations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  classical
  rintro ⟨A, p, e, f, x⟩
  exact congrArg (fun y => (⟨A, y⟩ : PartitionImage)) (Equiv.Perm.subtypeCongr.left_apply_subtype e f x)⟩

end GapPiecewisePermutations.Proofs
