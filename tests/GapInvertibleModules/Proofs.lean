import GapInvertibleModules.Article

namespace GapInvertibleModules.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, M, N, f, g, ⟨hm⟩, ⟨hn⟩, ⟨h⟩⟩
  intro x; exact (Module.Invertible.linearEquivOfLeftInverse h).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, M, N, f, g, ⟨hm⟩, ⟨hn⟩, ⟨h⟩⟩
  intro x; exact (Module.Invertible.linearEquivOfRightInverse h).apply_symm_apply x⟩

end GapInvertibleModules.Proofs
