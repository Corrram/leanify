import GapIntegerNormProducts.Article

namespace GapIntegerNormProducts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,⟨h⟩,x,y⟩
  exact map_mul (RingOfIntegers.norm (L := S) R) x y⟩

end GapIntegerNormProducts.Proofs
