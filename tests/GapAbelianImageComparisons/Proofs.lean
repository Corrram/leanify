import GapAbelianImageComparisons.Article

namespace GapAbelianImageComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,X,Y,f⟩
  exact (Abelian.coimageIsoImage' f).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,X,Y,f⟩
  exact (Abelian.imageIsoImage f).inv_hom_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,a,X,Y,f⟩
  exact Abelian.coimageImageComparison_eq_coimageImageComparison' f⟩

end GapAbelianImageComparisons.Proofs
