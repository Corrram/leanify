import GapFiniteChoiceCoordinates.Article

namespace GapFiniteChoiceCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨s,t,f⟩
  exact List.mem_pi t f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨s,t,f⟩
  exact Finset.mem_pi⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨s,t,f⟩
  exact Multiset.mem_pi s t f⟩

end GapFiniteChoiceCoordinates.Proofs
