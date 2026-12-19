import GapCartesianInitialComparisons.Article

namespace GapCartesianInitialComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,m,h,r,I,t,X⟩
  exact (mulZero (A := X) t).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,m,h,r,I,t,X⟩
  exact (powZero (B := X) t).hom_inv_id⟩

end GapCartesianInitialComparisons.Proofs
