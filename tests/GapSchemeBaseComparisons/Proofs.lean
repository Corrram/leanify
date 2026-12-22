import GapSchemeBaseComparisons.Article

namespace GapSchemeBaseComparisons.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,S,h⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,S,h,k,f,p⟩
  rfl⟩

end GapSchemeBaseComparisons.Proofs
