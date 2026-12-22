import GapSolidificationNaturality.Article

namespace GapSolidificationNaturality.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,f⟩
  exact (Condensed.profiniteSolidification (ULift.{1} ℤ)).naturality f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,f⟩
  exact (Condensed.profiniteSolidCounit (ULift.{1} ℤ)).naturality f⟩

end GapSolidificationNaturality.Proofs
