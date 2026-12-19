import GapLocalizationBaseChanges.Article

namespace GapLocalizationBaseChanges.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, S, A, s, a, h, M, ⟨hl⟩, ⟨ht⟩, f, x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, S, A, s, a, M⟩
  apply AlgEquiv.bijective⟩

end GapLocalizationBaseChanges.Proofs
