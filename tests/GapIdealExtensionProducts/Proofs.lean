import GapIdealExtensionProducts.Article

namespace GapIdealExtensionProducts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A, B, a, ⟨d⟩, ⟨e⟩, ⟨t⟩, I⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A, B, a, ⟨d⟩, ⟨e⟩, ⟨t⟩, I, J⟩
  exact map_mul (FractionalIdeal.extendedHom (FractionRing B) B) I J⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A, B, M, N, f, ⟨h⟩, I, J⟩
  exact FractionalIdeal.extended_add _ h I J⟩

end GapIdealExtensionProducts.Proofs
