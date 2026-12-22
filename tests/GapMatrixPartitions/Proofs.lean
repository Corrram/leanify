import GapMatrixPartitions.Article

namespace GapMatrixPartitions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨s, A⟩
  exact congrArg (fun M => (⟨s, M⟩ : RowPartitionMatrix)) (Matrix.fromRows_toRows A)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨s, A, B⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨s, A⟩
  exact congrArg (fun M => (⟨s, M⟩ : ColumnPartitionMatrix)) (Matrix.fromCols_toCols A)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨s, A, B⟩
  rfl⟩

end GapMatrixPartitions.Proofs
