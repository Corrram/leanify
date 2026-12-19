import GapFirstOrderIdentityMaps.Article

namespace GapFirstOrderIdentityMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,M,s⟩
  intro x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,M,s⟩
  intro x
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨L,M,s⟩
  intro x
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨L,M,s⟩
  intro x
  rfl⟩

end GapFirstOrderIdentityMaps.Proofs
