import GapVectorStateTraversals.Article

namespace GapVectorStateTraversals.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n,v,s⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨n,u,v,s⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨n,m,v,h⟩
  rfl⟩

end GapVectorStateTraversals.Proofs
