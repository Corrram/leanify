import GapFinitePartitionParts.Article

namespace GapFinitePartitionParts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro p
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨m,a,i⟩
  rfl⟩

end GapFinitePartitionParts.Proofs
