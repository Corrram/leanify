import GapNonunitalClosureInsertions.Article

namespace GapNonunitalClosureInsertions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,x⟩
  exact (NonUnitalSubring.gi R).l_u_eq x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,x⟩
  exact (NonUnitalSubsemiring.gi R).l_u_eq x⟩

end GapNonunitalClosureInsertions.Proofs
