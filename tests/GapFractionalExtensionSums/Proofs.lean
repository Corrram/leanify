import GapFractionalExtensionSums.Article

namespace GapFractionalExtensionSums.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,M,N,f,⟨h⟩,x,y⟩
  exact map_add (FractionalIdeal.extendedHom' (K := Localization M) (Localization N) h) x y⟩

end GapFractionalExtensionSums.Proofs
