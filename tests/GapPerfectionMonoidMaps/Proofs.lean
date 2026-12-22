import GapPerfectionMonoidMaps.Article

namespace GapPerfectionMonoidMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨M,m,N,n,p,⟨h⟩,x⟩
  exact (Perfection.liftMonoidHom p M N).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨M,m,N,n,p,f,x,y⟩
  exact map_mul (Perfection.mapMonoidHom p f) x y⟩

end GapPerfectionMonoidMaps.Proofs
