import GapRecoveringIdealSheaves.Article

namespace GapRecoveringIdealSheaves.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,h,I⟩
  have := h.down
  exact (Scheme.IdealSheafData.equivOfIsAffine (X := X)).symm_apply_apply I⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,I⟩
  exact Scheme.IdealSheafData.gci.u_l_eq _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,I⟩
  apply CategoryTheory.instIsIsoEqToHom
  simp⟩

end GapRecoveringIdealSheaves.Proofs
