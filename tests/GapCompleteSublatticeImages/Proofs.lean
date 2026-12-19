import GapCompleteSublatticeImages.Article

namespace GapCompleteSublatticeImages.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,l,f⟩
  intro A B
  exact Set.image_subset_iff⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,l,f⟩
  intro h x
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨L,l,S⟩
  intro T h
  exact ⟨S.copy_eq T h, rfl⟩⟩

end GapCompleteSublatticeImages.Proofs
