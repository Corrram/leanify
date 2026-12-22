import GapShortComplexReversals.Article

namespace GapShortComplexReversals.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, S⟩
  exact ⟨rfl, rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, X, Y, f, g, h⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V, v, a, X, Y, f, p, q, h⟩
  rfl⟩

end GapShortComplexReversals.Proofs
