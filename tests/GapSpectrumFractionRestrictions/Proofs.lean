import GapSpectrumFractionRestrictions.Article

namespace GapSpectrumFractionRestrictions.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,U,V,i,f⟩
  exact (StructureSheaf.isFractionPrelocal R R).res i f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,A,g,U,V,i,f⟩
  let := g
  exact (ProjectiveSpectrum.StructureSheaf.isFractionPrelocal A).res i f⟩

end GapSpectrumFractionRestrictions.Proofs
