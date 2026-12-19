import GapPartitionDiagrams.Article

namespace GapPartitionDiagrams.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n,p⟩
  exact YoungDiagram.card_ofPartition p⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro D
  exact YoungDiagram.ofPartition_toPartition rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨n,p⟩
  exact YoungDiagram.equivPartition.apply_symm_apply p⟩

end GapPartitionDiagrams.Proofs
