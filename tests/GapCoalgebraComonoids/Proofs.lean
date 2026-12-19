import GapCoalgebraComonoids.Article

namespace GapCoalgebraComonoids.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ e
  exact e.2.2.toLinearEquiv.bijective⟩

end GapCoalgebraComonoids.Proofs
