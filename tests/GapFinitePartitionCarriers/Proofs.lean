import GapFinitePartitionCarriers.Article

namespace GapFinitePartitionCarriers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,l,x,P⟩
  classical
  intro R s t b u h z
  exact Finset.mem_preimage (hf := Subtype.val_injective.injOn)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,l,x⟩
  classical
  intro h
  exact ⟨rfl,rfl⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨L,l,S⟩
  classical
  intro h
  rfl⟩

end GapFinitePartitionCarriers.Proofs
