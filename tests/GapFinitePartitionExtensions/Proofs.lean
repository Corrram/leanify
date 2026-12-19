import GapFinitePartitionExtensions.Article

namespace GapFinitePartitionExtensions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,l,x,P⟩
  classical
  intro y h
  exact P.parts_subset_extendOfLE h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,l,x,P⟩
  classical
  intro y h e
  exact P.card_extend y (x ⊔ y)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨L,l,x,P⟩
  classical
  intro y h
  exact P.parts_restrict h⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨L,l,x,P⟩
  classical
  intro y z
  exact P.mem_avoid⟩

end GapFinitePartitionExtensions.Proofs
