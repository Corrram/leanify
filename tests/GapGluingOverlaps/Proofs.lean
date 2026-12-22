import GapGluingOverlaps.Article

namespace GapGluingOverlaps.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨D,i,j⟩
  exact D.oneHypercover.w (i₁ := i) (i₂ := j) PUnit.unit⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,U,f,h⟩
  exact U.ι_glueMorphisms f h.down⟩

end GapGluingOverlaps.Proofs
