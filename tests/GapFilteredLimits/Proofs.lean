import GapFilteredLimits.Article

namespace GapFilteredLimits.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨T, A, B, b, f, g, s⟩
  exact isClosed_omegaLimit f g s⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨T, A, B, b, f, g, s⟩
  rfl⟩

end GapFilteredLimits.Proofs
