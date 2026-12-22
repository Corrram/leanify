import GapListCoordinateProducts.Article

namespace GapListCoordinateProducts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨l,t⟩
  exact Set.mk_preimage_tprod l t⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨f,a⟩
  change Set.up (f '' ({a} : Set ℕ)) = Set.up {f a}
  rw [Set.image_singleton]⟩

end GapListCoordinateProducts.Proofs
