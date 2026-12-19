import GapExhaustionsAndClosures.Article

namespace GapExhaustionsAndClosures.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨s,h⟩
  exact h.finiteExhaustion.iUnion_eq⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro s
  exact (Set.sUnionPowersetGI.choice_eq _ _).trans (Set.sUnionPowersetGI.l_u_eq s)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro r
  exact (Setoid.gi.choice_eq _ _).trans (Setoid.gi.l_u_eq r)⟩

end GapExhaustionsAndClosures.Proofs
