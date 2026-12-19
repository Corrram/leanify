import GapFractionCoordinates.Article

namespace GapFractionCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, ⟨h⟩, ⟨u⟩, x⟩
  exact IsFractionRing.num_den_reduced R x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, ⟨h⟩, ⟨u⟩, ⟨k⟩, x, hx⟩
  exact Ring.ordFrac_eq_ord R hx⟩

end GapFractionCoordinates.Proofs
