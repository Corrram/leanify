import GapLocalizedKernels.Article

namespace GapLocalizedKernels.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, A, h, M, P, Q, p, q, a, b, f, ⟨hp⟩, ⟨hq⟩, ⟨ht⟩, ⟨hu⟩, x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, S, M, N, f, ⟨h⟩, x⟩
  rfl⟩

end GapLocalizedKernels.Proofs
