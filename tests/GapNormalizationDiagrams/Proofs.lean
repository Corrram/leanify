import GapNormalizationDiagrams.Article

namespace GapNormalizationDiagrams.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,f,U,V,i⟩
  exact f.normalizationDiagramMap.naturality i.op⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,f,h,k,U⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,Y,f,h,k,U,V,i,j,e,a,b,c,d⟩
  exact Iso.hom_inv_id _⟩

end GapNormalizationDiagrams.Proofs
