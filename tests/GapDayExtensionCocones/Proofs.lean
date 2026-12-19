import GapDayExtensionCocones.Article

namespace GapDayExtensionCocones.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,m,V,v,w,F,G,h,X⟩
  exact (DayConvolution.isPointwiseLeftKanExtensionUnit F G X).desc_self⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,m,V,v,w,U,h,X⟩
  exact (DayConvolutionUnit.isPointwiseLeftKanExtensionCan (F := U) X).desc_self⟩

end GapDayExtensionCocones.Proofs
