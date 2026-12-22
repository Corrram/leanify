import GapQuadraticCurveMaps.Article

namespace GapQuadraticCurveMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, r, W, ij⟩
  exact W.isHomogeneous_addSubMap ij.1⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, r, W, ij⟩
  exact W.isHomogeneous_addSubMapCoeff ij⟩

end GapQuadraticCurveMaps.Proofs
