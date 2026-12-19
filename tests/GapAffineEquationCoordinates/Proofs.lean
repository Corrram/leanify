import GapAffineEquationCoordinates.Article

namespace GapAffineEquationCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,W,a,b,P⟩
  have := a.down
  have := b.down
  exact W.pointEquiv.symm_apply_apply P⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,W,a,b,p,h,P⟩
  have := a.down
  have := b.down
  exact (WeierstrassCurve.Affine.pointEquivSubtype (W' := W) (p := p) h.down).symm_apply_apply P⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,W,a,b,x,y,h⟩
  rfl⟩

end GapAffineEquationCoordinates.Proofs
