import GapFractionalIdealProducts.Article

namespace GapFractionalIdealProducts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,U,I,J⟩
  exact map_mul (FractionalIdeal.coeIdealHom U S) I J⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,U,I,J⟩
  exact map_mul (FractionalIdeal.coeSubmoduleHom U S) I J⟩

end GapFractionalIdealProducts.Proofs
