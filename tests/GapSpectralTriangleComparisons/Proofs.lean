import GapSpectralTriangleComparisons.Article

namespace GapSpectralTriangleComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,u,⟨d⟩,⟨z⟩,p,X,Y,⟨r⟩,t,f⟩
  exact (t.spectralObjectFunctor.mapIso f).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,u,⟨d⟩,⟨z⟩,p,i,j,k,⟨r⟩,t,X,⟨h⟩,⟨w⟩⟩
  exact (t.triangleω₁δObjIso i j k h w X).hom_inv_id⟩

end GapSpectralTriangleComparisons.Proofs
