import GapSpectrumStructureSections.Article

namespace GapSpectrumStructureSections.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,S,h,p⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro R
  rfl⟩

end GapSpectrumStructureSections.Proofs
