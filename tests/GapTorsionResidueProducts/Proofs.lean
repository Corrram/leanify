import GapTorsionResidueProducts.Article

namespace GapTorsionResidueProducts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨a⟩,I,n,x,y⟩
  exact map_mul (Ideal.rootsOfUnityMapQuot I n) x y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨a⟩,I,x,y⟩
  exact map_mul (Ideal.torsionMapQuot I) x y⟩

end GapTorsionResidueProducts.Proofs
