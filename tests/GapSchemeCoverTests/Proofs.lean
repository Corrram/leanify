import GapSchemeCoverTests.Article

namespace GapSchemeCoverTests.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,P,f,U⟩
  intro h
  exact IsZariskiLocalAtSource.iff_of_openCover U⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,P,f,U⟩
  intro h
  exact IsZariskiLocalAtTarget.iff_of_openCover U⟩

end GapSchemeCoverTests.Proofs
