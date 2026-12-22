import GapAffineOpenCoverRings.Article

namespace GapAffineOpenCoverRings.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,I,U,h,k,i⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,A,f,I,h⟩
  exact f.liftQuotient_comp I h⟩

end GapAffineOpenCoverRings.Proofs
