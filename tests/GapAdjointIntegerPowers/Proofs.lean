import GapAdjointIntegerPowers.Article

namespace GapAdjointIntegerPowers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨⟨b,h⟩,z⟩
  let a := Int.zpowLogGi ℝ h
  let c := Int.clogZPowGi ℝ h
  exact ⟨(a.choice_eq _ _).trans (a.leftInverse_u_l z), (c.choice_eq _ _).trans (c.l_u_eq z)⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro q
  exact (NNRat.gi.choice_eq _ _).trans (NNRat.gi.l_u_eq q)⟩

end GapAdjointIntegerPowers.Proofs
