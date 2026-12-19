import GapClosureChoiceMaps.Article

namespace GapClosureChoiceMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,l,c⟩
  intro x h
  exact c.gi.choice_eq x h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,l,S⟩
  exact ⟨fun h => giLowerClosureCoe.choice_eq S h, fun h => giUpperClosureCoe.choice_eq S h⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨L,l,S⟩
  exact ⟨fun h => giSSupIic.choice_eq S h, fun h => gciIciSInf.choice_eq (OrderDual.toDual S) h⟩⟩

end GapClosureChoiceMaps.Proofs
