import GapClosedFilterChoices.Article

namespace GapClosedFilterChoices.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,S⟩
  intro h
  exact (Filter.giGenerate A).choice_eq S h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,F⟩
  intro h
  exact Filter.giPrincipalKer.choice_eq F h⟩

end GapClosedFilterChoices.Proofs
