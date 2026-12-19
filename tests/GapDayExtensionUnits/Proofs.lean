import GapDayExtensionUnits.Article

namespace GapDayExtensionUnits.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,m,V,v,w,D,d,s,h,a,b⟩
  exact ⟨CategoryTheory.MonoidalCategory.LawfulDayConvolutionMonoidalCategoryStruct.isPointwiseLeftKanExtensionConvolutionExtensionUnit (C := C) (V := V) a b⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,m,V,v,w,D,d,s,h⟩
  exact ⟨CategoryTheory.MonoidalCategory.LawfulDayConvolutionMonoidalCategoryStruct.isPointwiseLeftKanExtensionUnitUnit C V D⟩⟩

end GapDayExtensionUnits.Proofs
