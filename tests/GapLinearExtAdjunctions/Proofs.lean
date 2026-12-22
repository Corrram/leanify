import GapLinearExtAdjunctions.Article

namespace GapLinearExtAdjunctions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, X⟩
  intro h F G b d u w j k e R q l m Y n r x
  exact (CategoryTheory.Adjunction.extLinearEquiv (X := X) (Y := Y) (n := n) e R).map_smul r x⟩

end GapLinearExtAdjunctions.Proofs
