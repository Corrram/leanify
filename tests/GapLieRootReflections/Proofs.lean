import GapLieRootReflections.Article

namespace GapLieRootReflections.Proofs
open Leanify.Types
open LieAlgebra

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,L,l,a,⟨z⟩,⟨f⟩,H,⟨c⟩,⟨t⟩,⟨s⟩,α,β⟩
  exact IsKilling.reflectRoot_isNonZero α β⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,L,l,a,⟨z⟩,⟨f⟩,H,⟨c⟩,⟨t⟩,⟨s⟩,e,x⟩
  exact (LieAlgebra.equivOfRootSystemEquiv e).symm_apply_apply x⟩

end GapLieRootReflections.Proofs
