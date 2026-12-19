import GapMonoidalCenterComparisons.Article

namespace GapMonoidalCenterComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,m,X,Y,Z⟩
  exact (Center.associator X Y Z).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,m,X⟩
  exact (Center.leftUnitor X).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,m,X⟩
  exact (Center.rightUnitor X).inv_hom_id⟩

end GapMonoidalCenterComparisons.Proofs
