import GapLocalizedInjections.Article

namespace GapLocalizedInjections.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, A, h, f, ⟨hf⟩, x⟩
  apply IsLocalization.Away.mapₐ_injective_of_injective; exact hf⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, A, h, M, P, Q, p, q, a, b, f, ⟨hp⟩, ⟨hq⟩, ⟨ht⟩, ⟨hu⟩, ⟨hf⟩⟩
  exact IsLocalization.mapₐ_injective_of_injective M P Q Q f hf⟩

end GapLocalizedInjections.Proofs
