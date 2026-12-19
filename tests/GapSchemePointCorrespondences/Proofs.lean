import GapSchemePointCorrespondences.Article

namespace GapSchemePointCorrespondences.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K,k,h,X,f,l,x⟩
  let := k
  have := h.down
  have := l.down
  exact (pointEquivClosedPoint f).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,S,f,h,o,U⟩
  have := h.down
  exact (f.irreducibleComponentsEquiv o.down).symm_apply_apply U⟩

end GapSchemePointCorrespondences.Proofs
