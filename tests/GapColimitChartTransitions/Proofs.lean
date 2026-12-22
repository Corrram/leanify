import GapColimitChartTransitions.Article

namespace GapColimitChartTransitions.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨S,J,c,D,d,i,j,h,a⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨S,J,c,D,d,i,j,h,a⟩
  let := c
  exact d.cocone_ι_transitionMap h a⟩

end GapColimitChartTransitions.Proofs
