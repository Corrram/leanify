import GapFirstOrderSymbolFamilies.Article

namespace GapFirstOrderSymbolFamilies.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨F,R⟩
  intro n
  exact ⟨rfl,rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro x _ _ n f r
  exact ⟨rfl,rfl⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨L,r⟩
  rfl⟩

end GapFirstOrderSymbolFamilies.Proofs
