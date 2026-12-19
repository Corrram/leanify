import GapProjectivePointCoordinates.Article

namespace GapProjectivePointCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K,k,d,W,P,Q⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K,k,W,P⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨K,k,d,W,P⟩
  let := k
  let := d
  exact (WeierstrassCurve.Projective.Point.toAffineAddEquiv W.toProjective).apply_symm_apply P⟩

end GapProjectivePointCoordinates.Proofs
