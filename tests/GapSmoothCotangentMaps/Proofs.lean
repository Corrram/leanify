import GapSmoothCotangentMaps.Article

namespace GapSmoothCotangentMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,I,J,⟨h⟩,P,x,y⟩
  exact map_add P.cotangentComplexAux x y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,I,J,⟨h⟩,P,x⟩
  exact DFunLike.congr_fun P.sectionCotangent_comp x⟩

end GapSmoothCotangentMaps.Proofs
