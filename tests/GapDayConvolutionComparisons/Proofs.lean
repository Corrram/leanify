import GapDayConvolutionComparisons.Article

namespace GapDayConvolutionComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,m,V,v,w,D,d,h,a,b,x,y⟩
  exact CategoryTheory.MonoidalCategory.InducedLawfulDayConvolutionMonoidalCategoryStructCore.convolutionUnitApp_eq V a b x y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,m,V,v,w,D,d,h,a,b,a',b',f,g⟩
  exact CategoryTheory.MonoidalCategory.InducedLawfulDayConvolutionMonoidalCategoryStructCore.tensorHom_eq (C := C) (V := V) f g⟩

end GapDayConvolutionComparisons.Proofs
