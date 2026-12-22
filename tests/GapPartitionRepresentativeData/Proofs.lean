import GapPartitionRepresentativeData.Article

namespace GapPartitionRepresentativeData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨P,i⟩
  exact congrArg (fun j => (⟨P,j⟩ : PartitionBlockIndex)) (P.partition.eq_of_mem (P.partition.mem_index _) (P.partition.some_mem i))⟩

end GapPartitionRepresentativeData.Proofs
