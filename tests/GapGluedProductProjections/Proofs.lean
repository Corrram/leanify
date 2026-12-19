import GapGluedProductProjections.Article

namespace GapGluedProductProjections.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,Z,U,f,g,s⟩
  exact Scheme.Pullback.gluedLift_p1 U f g s⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,Z,U,f,g,s⟩
  exact Scheme.Pullback.gluedLift_p2 U f g s⟩

end GapGluedProductProjections.Proofs
