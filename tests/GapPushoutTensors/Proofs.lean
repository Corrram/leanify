import GapPushoutTensors.Article

namespace GapPushoutTensors.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, S, A, B, s, a, b, i, j, ⟨u⟩, ⟨v⟩, ⟨h⟩, t⟩
  exact (Algebra.IsPushout.equiv R S A B).symm_apply_apply t⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, S, A, B, s, a, b, i, j, ⟨u⟩, ⟨v⟩, ⟨h⟩, x⟩
  rfl⟩

end GapPushoutTensors.Proofs
