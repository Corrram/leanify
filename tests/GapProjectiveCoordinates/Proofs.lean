import GapProjectiveCoordinates.Article

namespace GapProjectiveCoordinates.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,A,g,n,f,h⟩
  let := g
  exact Proj.opensRange_awayι A f h (Nat.succ_pos n)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,A,g,n,f,h⟩
  let := g
  exact (Proj.basicOpenIsoSpec A f h (Nat.succ_pos n)).inv_hom_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,A,g,n,f,h⟩
  let := g
  exact (Proj.basicOpenIsoAway A f h (Nat.succ_pos n)).hom_inv_id⟩

end GapProjectiveCoordinates.Proofs
