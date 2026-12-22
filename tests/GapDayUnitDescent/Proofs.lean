import GapDayUnitDescent.Article

namespace GapDayUnitDescent.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,m,V,v,w,⟨l⟩,⟨p⟩,⟨q⟩,F,f⟩
  exact CategoryTheory.MonoidalCategory.DayFunctor.ν_comp_unitDesc (F := F) f⟩

end GapDayUnitDescent.Proofs
