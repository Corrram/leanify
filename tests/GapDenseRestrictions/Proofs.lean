import GapDenseRestrictions.Article

namespace GapDenseRestrictions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X, Y, f, U, ⟨h, s⟩⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X, Y, f, U, ⟨h, s⟩⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X, Y, f, U, ⟨h, s⟩⟩
  rfl⟩

end GapDenseRestrictions.Proofs
