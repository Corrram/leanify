import GapExtremalObjectComparisons.Article

namespace GapExtremalObjectComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,Y,x,y⟩
  exact (IsInitial.uniqueUpToIso x y).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,Y,f,x⟩
  exact (IsInitial.equivOfIso f).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,X,Y,x,y⟩
  exact (IsTerminal.uniqueUpToIso x y).hom_inv_id⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨C,c,X,Y,f,x⟩
  exact (IsTerminal.equivOfIso f).symm_apply_apply x⟩

end GapExtremalObjectComparisons.Proofs
