import GapDayCorepresentingIsomorphisms.Article

namespace GapDayCorepresentingIsomorphisms.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,m,V,v,w,F,G,H⟩
  exact (CategoryTheory.MonoidalCategory.DayConvolution.associatorCorepresentingIso F G H).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,m,V,v,w,F⟩
  exact ⟨(CategoryTheory.MonoidalCategory.DayConvolutionUnit.leftUnitorCorepresentingIso F).inv_hom_id, (CategoryTheory.MonoidalCategory.DayConvolutionUnit.rightUnitorCorepresentingIso F).inv_hom_id⟩⟩

end GapDayCorepresentingIsomorphisms.Proofs
