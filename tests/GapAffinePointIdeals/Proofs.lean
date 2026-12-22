import GapAffinePointIdeals.Article

namespace GapAffinePointIdeals.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,W,x,y,h,c⟩
  exact (WeierstrassCurve.Affine.CoordinateRing.quotientXYIdealEquiv h.down).apply_symm_apply c⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K,k,W,x,y,h⟩
  let := k
  exact mul_inv_cancel _⟩

end GapAffinePointIdeals.Proofs
