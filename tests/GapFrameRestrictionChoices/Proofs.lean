import GapFrameRestrictionChoices.Article

namespace GapFrameRestrictionChoices.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,l,s⟩
  intro x h
  exact s.giRestrict.choice_eq x h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,l,s⟩
  intro x h
  exact s.giRestrict.choice_eq x h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨L,l,x⟩
  intro h
  exact Heyting.Regular.gi.choice_eq x h⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨L,l,f⟩
  intro h
  exact partialSups.gi.choice_eq f h⟩

end GapFrameRestrictionChoices.Proofs
