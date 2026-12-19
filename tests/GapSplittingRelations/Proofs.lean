import GapSplittingRelations.Article

namespace GapSplittingRelations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro K _ d
  exact Ideal.subset_span (Set.mem_range_self d)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro K _ d
  exact AlgebraicClosure.le_maxIdeal K (Ideal.subset_span (Set.mem_range_self d))⟩

end GapSplittingRelations.Proofs
