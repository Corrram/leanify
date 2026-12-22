import GapFilterBasisOperations.Article

namespace GapFilterBasisOperations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨s,t⟩
  exact ⟨rfl,rfl,rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨f,s⟩
  exact ⟨rfl,rfl⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro s
  exact ⟨rfl,rfl,rfl⟩⟩

end GapFilterBasisOperations.Proofs
