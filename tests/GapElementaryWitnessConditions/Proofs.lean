import GapElementaryWitnessConditions.Article

namespace GapElementaryWitnessConditions.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,s,⟨A,h⟩⟩
  let _ := s
  exact h.closure_eq_self⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,s⟩
  let _ := s
  exact fun x => Substructure.mem_top x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨L,s,p⟩
  rfl⟩

end GapElementaryWitnessConditions.Proofs
