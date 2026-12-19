import GapProductsOfCoordinateRings.Article

namespace GapProductsOfCoordinateRings.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,S⟩
  exact coprodSpec_inl R S⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨I,R,i⟩
  exact ι_sigmaSpec R i⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,Y,U⟩
  exact Iso.hom_inv_id _⟩

end GapProductsOfCoordinateRings.Proofs
