import GapComponentIdealSheaves.Article

namespace GapComponentIdealSheaves.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,h,Z,k⟩
  have := h.down
  exact X.irreducibleComponentIdeal_def Z k⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,h,Z,k⟩
  have := h.down
  exact inferInstanceAs (IsClosedImmersion (X.irreducibleComponentIdeal Z k).subschemeι)⟩

end GapComponentIdealSheaves.Proofs
