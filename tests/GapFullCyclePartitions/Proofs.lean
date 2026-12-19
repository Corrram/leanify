import GapFullCyclePartitions.Article

namespace GapFullCyclePartitions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact Equiv.Perm.filter_parts_partition_eq_cycleType⟩

end GapFullCyclePartitions.Proofs
