import GapSchemeUnderlyingFunctions.Article

namespace GapSchemeUnderlyingFunctions.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,f,g,h⟩
  exact f.copyBase_eq g h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,f,g⟩
  exact AlgebraicGeometry.emptyIsInitial.hom_ext f g⟩

end GapSchemeUnderlyingFunctions.Proofs
