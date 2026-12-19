import GapFirstOrderInterpretationCarriers.Article

namespace GapFirstOrderInterpretationCarriers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x m n f r v
  exact ⟨rfl,True.intro⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,T,M,s,⟨h⟩,⟨i⟩⟩
  rfl⟩

end GapFirstOrderInterpretationCarriers.Proofs
