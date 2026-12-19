import GapReindexedSpectralObjects.Article

namespace GapReindexedSpectralObjects.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,u,⟨d⟩,⟨z⟩,p,I,v,X,F,D⟩
  exact (X.precomp F).ω₂_obj_distinguished D⟩

end GapReindexedSpectralObjects.Proofs
