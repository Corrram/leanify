import GapExactPairingComparisons.Article

namespace GapExactPairingComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,m,X,Y,Z,h,t⟩
  exact (leftDualIso h t).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,m,X,Y,Z,h,t⟩
  exact (rightDualIso h t).inv_hom_id⟩

end GapExactPairingComparisons.Proofs
