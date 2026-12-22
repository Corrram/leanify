import GapImmersionFactorizations.Article

namespace GapImmersionFactorizations.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,f,h⟩
  have := h.down
  exact f.liftCoborder_ι⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,Z,f,g,h,k⟩
  have := h.down
  exact IsClosedImmersion.lift_fac f g k.down⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,I⟩
  rfl⟩

end GapImmersionFactorizations.Proofs
