import GapSpreadingRationalMaps.Article

namespace GapSpreadingRationalMaps.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,S,a,b,h,l,f⟩
  have := h.down
  have := l.down
  exact Scheme.RationalMap.fromFunctionField_ofFunctionField a b f.val f.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,S,a,b,h,l,f⟩
  have := h.down
  have := l.down
  exact (Scheme.RationalMap.equivFunctionField a b).symm_apply_apply f⟩

end GapSpreadingRationalMaps.Proofs
