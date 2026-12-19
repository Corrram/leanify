import GapRigidDualComparisons.Article

namespace GapRigidDualComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,m,X,Y,h,f⟩
  exact ((leftDualFunctor C).mapIso f).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,m,X,Y,h,f⟩
  exact ((rightDualFunctor C).mapIso f).inv_hom_id⟩

end GapRigidDualComparisons.Proofs
