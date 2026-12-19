import GapPrimitiveRootModels.Article

namespace GapPrimitiveRootModels.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,x,⟨h⟩,⟨k⟩⟩
  exact IsAdjoinRoot.mkOfAdjoinEqTop_root h (Algebra.adjoin_eq_top_of_primitive_element h.isAlgebraic k)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,x,⟨h⟩,⟨k⟩⟩
  exact IsAdjoinRoot.mkOfAdjoinEqTop_root h (Algebra.adjoin_eq_top_of_primitive_element h.isAlgebraic k)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,S,s,a,f,⟨h⟩,x⟩
  exact (AdjoinRoot.equiv S R f h).symm_apply_apply x⟩

end GapPrimitiveRootModels.Proofs
