import GapCyclotomicCharacterValues.Article

namespace GapCyclotomicCharacterValues.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨h⟩,p,⟨a⟩,⟨_b⟩,g⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨h⟩,p,⟨a⟩,⟨_b⟩,f,g⟩
  exact map_mul (cyclotomicCharacter R p) f g⟩

end GapCyclotomicCharacterValues.Proofs
