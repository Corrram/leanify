import GapReductsAndExpansions.Article

namespace GapReductsAndExpansions.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,T,M⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,M,f⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨L,M,f⟩
  ext n c <;> cases c⟩

end GapReductsAndExpansions.Proofs
