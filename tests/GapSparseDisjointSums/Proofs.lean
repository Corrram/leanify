import GapSparseDisjointSums.Article

namespace GapSparseDisjointSums.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X, Y, f, g⟩
  exact congrArg (fun u => (⟨X, Y, u⟩ : SparseUnionOutput)) (Finsupp.sumElim_eq_add f g)⟩

end GapSparseDisjointSums.Proofs
