import GapSmoothWeightsData.Article

namespace GapSmoothWeightsData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro p
  exact p.2.2.1.nonneg' _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro p
  exact p.2.2.1.sum_eq_one' _ (Set.mem_univ _)⟩

end GapSmoothWeightsData.Proofs
