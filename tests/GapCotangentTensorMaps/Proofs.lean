import GapCotangentTensorMaps.Article

namespace GapCotangentTensorMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,T,t,b,I,⟨h⟩,x⟩
  exact (Ideal.tensorCotangentEquiv R T I).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,T,t,b,I,x,y⟩
  exact map_add (Ideal.tensorCotangentHom R T I) x y⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,S,s,a,T,t,b,I,J,f,⟨h⟩,x,y⟩
  exact map_add (Ideal.mapCotangent I J f h) x y⟩

end GapCotangentTensorMaps.Proofs
