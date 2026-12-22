import GapChoiceSetData.Article

namespace GapChoiceSetData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X x p rfl
  exact Set.mem_singleton x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro X p q r A hA B hB rfl
  intro x hx
  exact (hB x).mpr (Or.inl ((hA x).mp hx))⟩

end GapChoiceSetData.Proofs
