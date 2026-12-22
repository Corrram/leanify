import GapSpectrumFiberMaps.Article

namespace GapSpectrumFiberMaps.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,S,h,p⟩
  exact Iso.hom_inv_id _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,f,x⟩
  exact f.asFiberHom_fiberToSpecResidueField x⟩

end GapSpectrumFiberMaps.Proofs
