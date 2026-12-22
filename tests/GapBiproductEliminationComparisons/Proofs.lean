import GapBiproductEliminationComparisons.Article

namespace GapBiproductEliminationComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,⟨h⟩,X,Y,U,V,f,⟨t⟩⟩
  exact (Biprod.isoElim f).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,⟨h⟩,X,Y,U,V,f,g,j,k,⟨t⟩,⟨r⟩⟩
  exact (Biprod.isoElim' f g j k).inv_hom_id⟩

end GapBiproductEliminationComparisons.Proofs
