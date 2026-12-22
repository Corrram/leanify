import GapIntegerRecursionBranches.Article

namespace GapIntegerRecursionBranches.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨b,n⟩
  induction n with
  | zero => simp [Int.inductionOn'.pos, Int.inductionOn'.neg]
  | succ n ih => simp [Int.inductionOn'.pos, Int.inductionOn'.neg, ih.1, ih.2]⟩

end GapIntegerRecursionBranches.Proofs
