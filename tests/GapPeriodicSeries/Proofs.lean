import GapPeriodicSeries.Article

namespace GapPeriodicSeries.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨N, ⟨z⟩, f, ⟨s, h⟩, a⟩
  exact ZMod.LFunction_eq_LSeries f h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨N, ⟨z⟩, f, ⟨s, h⟩, a⟩
  exact ZMod.completedLFunction_const_mul a f s⟩

end GapPeriodicSeries.Proofs
