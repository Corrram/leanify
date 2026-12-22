import GapFiberPartitionIndices.Article

namespace GapFiberPartitionIndices.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,I,f,g,h⟩
  exact h⟩

end GapFiberPartitionIndices.Proofs
