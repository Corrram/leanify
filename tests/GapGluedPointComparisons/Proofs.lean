import GapGluedPointComparisons.Article

namespace GapGluedPointComparisons.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨D,i,j,x,y⟩
  exact D.ι_eq_iff i j x y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨D,⟨i,x⟩,j,y⟩
  intro h
  exact (D.ι_eq_iff j i y x).mp ((D.ι_eq_iff i j x y).mpr h).symm⟩

end GapGluedPointComparisons.Proofs
