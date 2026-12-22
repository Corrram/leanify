import GapLocalHomogeneousFractions.Article

namespace GapLocalHomogeneousFractions.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,A,g,U,s⟩
  exact s.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,A,g,x,f⟩
  rfl⟩

end GapLocalHomogeneousFractions.Proofs
