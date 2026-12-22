import GapOpenSchemeLimitCones.Article

namespace GapOpenSchemeLimitCones.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨J,k,D,c,i,U⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨J,k,D,c,h,q,i,U⟩
  let := k
  have := q.down
  exact (isLimitOpensCone D c h i U).lift_self⟩

end GapOpenSchemeLimitCones.Proofs
