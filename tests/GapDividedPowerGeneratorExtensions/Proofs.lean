import GapDividedPowerGeneratorExtensions.Article

namespace GapDividedPowerGeneratorExtensions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,M,m,a,S,s,b,I,h,g,⟨j⟩,n,x⟩
  exact DividedPowerAlgebra.lift_apply_dp h j n x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,M,m,a,S,s,b,I,h,g,⟨j⟩,x⟩
  exact DividedPowerAlgebra.lift_embed_apply h j x⟩

end GapDividedPowerGeneratorExtensions.Proofs
