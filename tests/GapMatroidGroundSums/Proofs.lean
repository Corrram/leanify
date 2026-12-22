import GapMatroidGroundSums.Article

namespace GapMatroidGroundSums.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X, Y, M, N⟩
  exact congrArg (fun S => (⟨X ⊕ Y, S⟩ : MatroidTaggedSet)) (Matroid.sum_ground M N)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨I, X, M⟩
  exact congrArg (fun S => (⟨I × X, S⟩ : MatroidTaggedSet)) (Matroid.sum'_ground_eq M)⟩

end GapMatroidGroundSums.Proofs
