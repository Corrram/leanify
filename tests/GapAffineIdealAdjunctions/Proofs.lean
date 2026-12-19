import GapAffineIdealAdjunctions.Article

namespace GapAffineIdealAdjunctions.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,f,h,U⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,w,c⟩
  exact AlgebraicCycle.map_id w c⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,I,J⟩
  exact (Scheme.IdealSheafData.gci (X := X)).gc I J.ideal⟩

end GapAffineIdealAdjunctions.Proofs
