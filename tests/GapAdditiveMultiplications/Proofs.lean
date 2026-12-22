import GapAdditiveMultiplications.Article

namespace GapAdditiveMultiplications.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ a
  exact map_zero (AddMonoid.End.mulRight a)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ a
  exact map_zero (AddMonoid.End.mulLeft a)⟩

end GapAdditiveMultiplications.Proofs
