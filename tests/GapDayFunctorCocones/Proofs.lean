import GapDayFunctorCocones.Article

namespace GapDayFunctorCocones.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,m,V,v,w,⟨l⟩,⟨p⟩,⟨q⟩,F,G,X⟩
  exact (LawfulDayConvolutionMonoidalCategoryStruct.isPointwiseLeftKanExtensionConvolutionExtensionUnit (C := C) (V := V) F G X).desc_self⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,m,V,v,w,⟨l⟩,⟨p⟩,⟨q⟩,X⟩
  exact (LawfulDayConvolutionMonoidalCategoryStruct.isPointwiseLeftKanExtensionUnitUnit C V (DayFunctor C V) X).desc_self⟩

end GapDayFunctorCocones.Proofs
