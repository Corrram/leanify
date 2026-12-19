import GapDiscreteArrayEncodings.Article

namespace GapDiscreteArrayEncodings.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,f,g⟩
  exact fun h => Digraph.mk'.injective h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨D,T,f,h⟩
  obtain rfl := h.down
  rfl⟩

end GapDiscreteArrayEncodings.Proofs
