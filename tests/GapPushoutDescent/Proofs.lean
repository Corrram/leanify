import GapPushoutDescent.Article

namespace GapPushoutDescent.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, S, A, B, s, a, b, i, j, ⟨u⟩, ⟨v⟩, ⟨h⟩, f, g, x⟩
  exact Algebra.pushoutDesc_left B f g (fun _ _ => mul_comm _ _) x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, S, A, B, s, a, b, i, j, ⟨u⟩, ⟨v⟩, ⟨h⟩, f, g, x⟩
  exact Algebra.pushoutDesc_right B f g (fun _ _ => mul_comm _ _) x⟩

end GapPushoutDescent.Proofs
