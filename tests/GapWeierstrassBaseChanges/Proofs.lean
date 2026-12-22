import GapWeierstrassBaseChanges.Article

namespace GapWeierstrassBaseChanges.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,d,v,K,k,a,l,W,h⟩
  have := d.down
  have := v.down
  let := k
  let := a
  have := l.down
  have := h.down
  exact WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction (W := W) R⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K,k,d,W,P⟩
  let := k
  let := d
  exact WeierstrassCurve.Affine.Point.map_id (W' := W) P⟩

end GapWeierstrassBaseChanges.Proofs
