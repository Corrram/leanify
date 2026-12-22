import GapSkewAdjointTransport.Article

namespace GapSkewAdjointTransport.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ x
  rcases x with ⟨k,l,j,e,y⟩
  let f := (skewAdjointLieSubalgebraEquiv j e)
  change (⟨k,l,j,e,f.symm (f y)⟩ : BilinearSkewTransport R) = ⟨k,l,j,e,y⟩
  rw [LieEquiv.symm_apply_apply]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ x
  rcases x with ⟨k,l,j,e,y⟩
  let f := (skewAdjointMatricesLieSubalgebraEquivTranspose j e.val e.property)
  change (⟨k,l,j,e,f.symm (f y)⟩ : MatrixSkewTransport R) = ⟨k,l,j,e,y⟩
  rw [LieEquiv.symm_apply_apply]⟩

end GapSkewAdjointTransport.Proofs
