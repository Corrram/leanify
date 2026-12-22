import GapDependentMatrixEntries.Article

namespace GapDependentMatrixEntries.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨f,i⟩
  exact ⟨rfl,rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨m,i,j⟩
  rfl⟩

end GapDependentMatrixEntries.Proofs
