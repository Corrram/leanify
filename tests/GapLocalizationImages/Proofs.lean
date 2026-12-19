import GapLocalizationImages.Article

namespace GapLocalizationImages.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, ⟨hd⟩, M, ⟨h⟩⟩
  exact Localization.subalgebra.ofField_eq (FractionRing R) M h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, ⟨hd⟩, M, ⟨h⟩, x⟩
  exact (Localization.mapToFractionRing (FractionRing R) M (Localization M) h).commutes x⟩

end GapLocalizationImages.Proofs
