import GapEndpointStructureRestrictions.Article

namespace GapEndpointStructureRestrictions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L, l, f⟩
  intro x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L, l, f⟩
  intro x
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨L, l, f⟩
  intro x
  exact ⟨rfl, rfl⟩⟩

end GapEndpointStructureRestrictions.Proofs
