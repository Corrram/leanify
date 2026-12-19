import GapTraceCoordinates.Article

namespace GapTraceCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K, L, k, l, h, I, ⟨hf⟩, ⟨hs⟩, ⟨hi⟩, d, b, x, i⟩
  exact Module.Basis.traceDual_repr_apply b x i⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K, L, k, l, h, I, b, i, f⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨K, L, k, l, h, I, b, e, i, j⟩
  rfl⟩

end GapTraceCoordinates.Proofs
