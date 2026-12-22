import GapOppositeTriangleRotations.Article

namespace GapOppositeTriangleRotations.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated Opposite

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,u,⟨d⟩,⟨z⟩,p,T⟩
  exact (Pretriangulated.Opposite.rotateTriangleOpEquivalenceInverseObjRotateUnopIso T).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,u,⟨d⟩,⟨z⟩,p,F,h⟩
  exact (F.opMapTriangleCompTriangleOpEquivalenceInverse).hom_inv_id⟩

end GapOppositeTriangleRotations.Proofs
