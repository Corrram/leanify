import GapComplementComponents.Article

namespace GapComplementComponents.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, G, K, L, ⟨h⟩, c⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, G, K, c⟩
  rfl⟩

end GapComplementComponents.Proofs
