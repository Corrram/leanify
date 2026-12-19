import GapValuativeSchemeTests.Article

namespace GapValuativeSchemeTests.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,f⟩
  exact ValuativeCriterion.iff⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro P
  exact geometrically_eq_universally P⟩

end GapValuativeSchemeTests.Proofs
