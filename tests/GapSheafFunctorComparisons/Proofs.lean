import GapSheafFunctorComparisons.Article

namespace GapSheafFunctorComparisons.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,S,f⟩
  exact Iso.hom_inv_id _⟩

end GapSheafFunctorComparisons.Proofs
