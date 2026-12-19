import GapAffineSheafComparisonMaps.Article

namespace GapAffineSheafComparisonMaps.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,M,N,f⟩
  exact (SpecModulesToSheafFullyFaithful (R := R)).preimage_map f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,M⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,S,f,M⟩
  exact Iso.hom_inv_id _⟩

end GapAffineSheafComparisonMaps.Proofs
