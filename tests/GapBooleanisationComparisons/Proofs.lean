import GapBooleanisationComparisons.Article

namespace GapBooleanisationComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,l,x,y⟩
  exact ⟨Booleanisation.lift_le_comp, Booleanisation.lift_lt_lift⟩⟩

end GapBooleanisationComparisons.Proofs
