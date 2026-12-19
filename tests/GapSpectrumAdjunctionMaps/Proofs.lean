import GapSpectrumAdjunctionMaps.Article

namespace GapSpectrumAdjunctionMaps.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,r⟩
  exact X.toΓSpecSheafedSpace_app_eq r⟩

end GapSpectrumAdjunctionMaps.Proofs
