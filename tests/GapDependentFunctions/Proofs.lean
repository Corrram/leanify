import GapDependentFunctions.Article

namespace GapDependentFunctions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A, B, C, f⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A, B, C, g⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A, D, B, E, f, g, ⟨a, b⟩⟩
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨A, D, B, E, f, g, ⟨a, b⟩⟩
  rfl⟩

end GapDependentFunctions.Proofs
