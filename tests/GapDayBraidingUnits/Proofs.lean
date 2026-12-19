import GapDayBraidingUnits.Article

namespace GapDayBraidingUnits.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,m,V,v,w,b,e,F,G,h,k,x,y⟩
  exact ⟨CategoryTheory.MonoidalCategory.DayConvolution.unit_app_braiding_hom_app F G x y, CategoryTheory.MonoidalCategory.DayConvolution.unit_app_braiding_inv_app F G x y⟩⟩

end GapDayBraidingUnits.Proofs
