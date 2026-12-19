import GapInvertibleDuals.Article

namespace GapInvertibleDuals.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, M, ⟨h⟩, x⟩
  exact (Module.Invertible.linearEquiv R M).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, M, N, e, x⟩
  exact (Module.Invertible.linearEquivDual e).symm_apply_apply x⟩

end GapInvertibleDuals.Proofs
