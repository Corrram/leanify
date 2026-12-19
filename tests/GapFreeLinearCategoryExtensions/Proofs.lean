import GapFreeLinearCategoryExtensions.Article

namespace GapFreeLinearCategoryExtensions.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,C,c,a,v,F⟩
  exact (CategoryTheory.Free.embeddingLiftIso R F).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,C,c,a,v,F,L,⟨b⟩,⟨u⟩,e⟩
  exact (CategoryTheory.Free.liftUnique R F L e).hom_inv_id⟩

end GapFreeLinearCategoryExtensions.Proofs
