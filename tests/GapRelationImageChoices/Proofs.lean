import GapRelationImageChoices.Article

namespace GapRelationImageChoices.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,B,f⟩
  intro s r h
  exact ⟨(giMapOnFun s).choice_eq r h, (giMapBicompl s s).choice_eq r h⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,B,f⟩
  intro s r h
  exact ⟨(gciMapOnFun s).choice_eq r h, (gciMapBicompl s s).choice_eq r h⟩⟩

end GapRelationImageChoices.Proofs
