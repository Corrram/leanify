import GapRelativeRationalMaps.Article

namespace GapRelativeRationalMaps.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,S,a,b,h,l,f⟩
  let := a
  let := b
  have := h.down
  have := l.down
  exact (Scheme.RationalMap.equivFunctionFieldOver (X := X) (Y := Y) (S := S)).symm_apply_apply f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,f⟩
  exact f.openCoverDomain.covers⟩

end GapRelativeRationalMaps.Proofs
