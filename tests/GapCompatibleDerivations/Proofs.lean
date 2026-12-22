import GapCompatibleDerivations.Article

namespace GapCompatibleDerivations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A, B, h, x, a⟩
  exact Derivation.Compatible.apply x a⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A, B, h, x, y, ⟨e⟩⟩
  rfl⟩

end GapCompatibleDerivations.Proofs
