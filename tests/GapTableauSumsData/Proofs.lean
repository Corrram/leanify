import GapTableauSumsData.Article

namespace GapTableauSumsData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  apply congrArg (Nat.cast : ℕ → ℝ)
  refine Finset.sum_congr rfl ?_
  intro c hc
  exact ite_eq_left (show (c.1, c.2) ∈ D from hc)⟩

end GapTableauSumsData.Proofs
