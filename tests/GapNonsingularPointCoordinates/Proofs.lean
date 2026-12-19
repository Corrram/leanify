import GapNonsingularPointCoordinates.Article

namespace GapNonsingularPointCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,W,P⟩
  exact W.nonsingularPointEquiv.symm_apply_apply P⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,W,p,h,P⟩
  exact (WeierstrassCurve.Affine.nonsingularPointEquivSubtype (W' := W) (p := p) h.down).symm_apply_apply P⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,W,x,y,h⟩
  rfl⟩

end GapNonsingularPointCoordinates.Proofs
