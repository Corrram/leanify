import GapSquareFactorBounds.Article

namespace GapSquareFactorBounds.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro n
  exact Nat.minSqFac_has_prop n⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨n,k,h⟩
  dsimp only
  rw [Nat.minSqFacAux]
  simp [h]⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨p,d,i,h⟩
  exact ((Nat.giCountNth h).choice_eq _ _).trans ((Nat.giCountNth h).l_u_eq i)⟩

end GapSquareFactorBounds.Proofs
