import GapRationalGenericPoints.Article

namespace GapRationalGenericPoints.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,h,f⟩
  have := h.down
  exact Scheme.RationalMap.fromFunctionField_toRationalMap f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,h,k,f⟩
  have := h.down
  have := k.down
  exact f.toRationalMap_toPartialMap⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,Y,S,a,b,h⟩
  exact h.down.partialIso_isOver⟩

end GapRationalGenericPoints.Proofs
