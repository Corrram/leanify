import GapRelativeIdealNorms.Article

namespace GapRelativeIdealNorms.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, S, h, ⟨hr⟩, ⟨hs⟩, ⟨hf⟩, ⟨ht⟩, I⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, S, h, ⟨hr⟩, ⟨hs⟩, ⟨hf⟩, ⟨ht⟩, I, J⟩
  exact map_mul (Ideal.relNorm R) I J⟩

end GapRelativeIdealNorms.Proofs
